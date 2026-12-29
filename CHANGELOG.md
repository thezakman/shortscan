# Changelog

Release dates are shown where a release commit exists.

## 1.96.1 (2026-12-29)

- Dotfiles such as `.env` are now flagged as sensitive, and `.env` is queued for
  the source-disclosure probe.
- WebDAV name-lift: falls back to the href when a server returns a path-like
  `displayname`, and no longer lists already-known names with spaces as new.
- `--desync-probe` frames responses properly, so a status line echoed in a body
  is no longer counted as a separate response.
- Updated Go to 1.26.12 and `golang.org/x/net` to 0.64.0, clearing four
  `govulncheck` advisories. Removed the redundant `pkg/maths` package.

## 1.96.0 (2026-12-17)

- NemesIIS: **CRITICAL false-positive fix.** The check paths matched the marker
  anywhere in the response body without checking the status code or whether the
  body was an IIS/ASP.NET detailed-error page. Every modern IIS 10 with
  Detailed Errors enabled echoes the request URL (including our random marker,
  which lives inside that URL) into its 400/404/500 error body — so a target
  that REJECTED the payload with 400 Bad Request looked "vulnerable" to
  shortscan because the echoed marker was treated as a real r.Write output.
  Caught by sending the exact payload with `curl --path-as-is` and comparing
  the body byte-for-byte against a benign URL of the same shape (both ended
  in the same error page carrying the marker).

  Fix: new `nemesIsErrorPage(status, body)` helper gates both the universal
  marker regex and the csharp marker substring. A hit now requires:
  1. Status in the 2xx range
  2. Body is NOT an IIS/ASP.NET detailed-error page (titles, `Server Error in`,
     `HTTP Error `, the Requested URL / Physical Path / Module labels)
  3. The marker still appears in the body (universal also keeps its
     per-run `X-<rand>` response-header channel as a secondary signal)
  The csharp check's header-fallback is likewise gated to 2xx.

## 1.95.0 (2026-12-17)

- NemesIIS: **new `inline` exec mode** and **3-phase auto fallback** for
  targets whose edge rejects even the csharp shell payload. On a host where
  http.sys's effective UrlSegmentMaxLength is below ~218 bytes — a lowered
  registry value or (more commonly) an edge/CDN with a stricter path cap —
  the csharp shell payload (218 bytes decoded) is 400-rejected even though
  the csharp check (90 bytes) landed. The new `inline` mode embeds the
  command directly in the payload (no `Request.Headers["X-xxx"]` lookup,
  saves ~13 bytes), so short commands like `whoami` fit at ~205 bytes.
- `--cmd` on `technique=auto` now sweeps **universal → csharp shell →
  csharp inline**, early-exit on the first hit. The result line names the
  pair that actually landed, e.g. `(sweep landed via csharp, exec=inline)`.
- `inline` is csharp-only (universal has no inline VB form); pinning
  `--nemesiis-technique universal --nemesiis-exec inline` is rejected in
  validation. Caveats: inline grows with the command length, so very long
  payloads may not fit on strict edges — use `shell` or `temp` for those
  when the budget allows.

## 1.94.0 (2026-12-17)

- NemesIIS: **`--cmd` with technique=auto now sweeps universal → csharp** the same
  way the check does. v1.90–1.93 hard-resolved auto→universal at parse time, so
  a `--nemesiis --cmd whoami <url>` against a target with a lowered
  `UrlSegmentMaxLength` — where the universal payload (255–258 bytes) is
  rejected 400 but csharp (119 bytes) lands — looked like it couldn't exploit a
  target the check had just confirmed vulnerable. The exec now falls back to
  csharp automatically, coercing `temp`/empty exec mode to `shell` (csharp has
  no VB temp payload). Explicit `--nemesiis-technique universal|csharp` and
  `--nemesiis-exec temp|shell|psi|stage` still pin a specific pair.
- Output: the exec result line now says which technique actually landed when
  the sweep had to fall back — e.g. `(sweep landed via csharp, exec=shell)`.
  JSON records carry the landed technique in the `technique` field.

## 1.93.2 (2026-12-16)

- `-v` alone now behaves as `-v 1` (lifted into os.Args by a small pre-parse
  pass before go-arg sees the flags). Was: `-v` without a number bailed with
  `missing value for -v` because the flag is typed as int. `-v 0|1|2`
  (explicit number) and `--verbose` continue to work.

## 1.93.1 (2026-12-16)

- New `--verbose` flag, alias for `-v 1`. The `-v` short form is numeric
  (`-v 0|1|2`) consistent with every other probe, but `-v` alone threw
  `missing value for -v` — Unix habit is to use the long form as a bool.
  `--verbose` now does that. `-v` with an explicit number still wins
  (`--verbose -v 2` = `-v 2`).

## 1.93.0 (2026-12-16)

- NemesIIS: **critical fix** — every VB payload (`check`, `spawn`, `read`,
  `shell`, `psi`, `stage`) was blowing http.sys's `UrlSegmentMaxLength`.
  `nemesAssertSegment` counted runes (code points), but http.sys counts the
  UTF-8-decoded URL segment in BYTES — and each curly quote (U+201C/U+201D)
  and line separator (U+2028) injected costs 3 bytes per use, so what passed
  our local check as 240 runes landed on the wire as ~380 bytes. Targets
  without a raised `UrlSegmentMaxLength` answered 400 Bad Request to every
  attempt, including the `--nemesiis-technique csharp` exploit command the
  v1.91/1.92 check hits suggested. Fix: `len(segment)` (Go strings are UTF-8,
  so `len` == byte count) matches what http.sys actually enforces.

  Payloads rewritten to fit 260 bytes decoded:
  - `check` loses the `r.Flush` form; the response-header channel moves into
    a single `r.AddHeader(...)` call (218 bytes without the header, 258 with).
  - `spawn` replaces `.NET Diagnostics.Process.Start(New ProcessStartInfo…)`
    (~278 bytes, over) with `WScript.Shell.Run(cmd, 0, True)` (209 bytes).
    `bWaitOnReturn=True` so the request still blocks until the command
    finishes and `%TEMP%` has both files. `nemesBuildCmdline` prefixes
    `cmd /c ` onto the user command (Run invokes a command line directly).
  - `shell` inlines `h.Response.Write(CreateObject(...).Exec(...).StdOut.ReadAll())`
    as a single expression (255 bytes).
  - `read` uses 3-char randomised %TEMP% file names (252 bytes).
  - `stage` drops the `"OK"` echo (212 bytes); a 200 OK status is the
    dispatched signal.
  - `psi` is 285 bytes and needs `--nemesiis-max-segment 290+`. The diagnose
    path already nudges operators to the flag; the `psi` payload also drops
    the `Chr(1)` separator between stdout and stderr, so the response body
    now carries them concatenated with nothing between them. Use `temp` mode
    when distinct streams matter.
- New `TestNemesAllPayloadsFitDefaultBudget` guards against this class of
  regression: a payload that grows past 260 bytes under the default-sized
  randomised identifiers fails CI before shipping.

## 1.92.0 (2026-12-16)

- NemesIIS: **`[VULNERABLE]`** (red, no `!!`) replaces the old `[!! VULNERABLE]`
  / `[!! RCE]` / `[!! CVE-2026-142748]` markers in all three hit lines (check,
  exec, auto hook). Less shouty, same signal.
- NemesIIS: per-candidate trace under **`-v`**. `-v 1` prints one `[v] [i/N]
  <family> <short> -> <status>  body="..."` line per attempt so you can see
  each probe go out and debug false negatives; `-v 2` raises the body preview
  to ~400 chars and adds the full URL path. Works for every technique and
  every exec mode. Human output only; JSON/ndjson/csv modes already carry
  per-record data inline.
- NemesIIS: remove the status bar's redundant `target N/M` prefix under
  `-l` / `@file` / stdin. The per-host header already carries `[N/M]`; the
  bar now just shows the per-candidate `[k/total]` and the family + landing.

## 1.91.1 (2026-12-16)

- NemesIIS fix: the csharp shell/psi exec payload used
  `System.Diagnostics.Process.Start(new System.Diagnostics.ProcessStartInfo…)`
  which weighed in at 296 chars with a realistic randomised header name —
  36 over the 260-char http.sys segment budget, so every csharp exec request
  bailed before hitting the wire. DefaultWsdlHelpGenerator.aspx already imports
  `System.Diagnostics`, so the payload now uses `Process` / `ProcessStartInfo`
  bare and fits at 258 chars. Also: `nemesDiagnose` now recognises the
  "injection segment is ... > ..." error and suggests `--nemesiis-max-segment`
  / a lighter mode instead of the generic "No hit" diagnosis.

## 1.91.0 (2026-12-16)

- NemesIIS: show **target progress** under `-l` / `@file` / stdin. The per-host
  header now carries `[N/M]` (e.g. `[NEMESIIS] [12/40] https://host/`) and the
  live stderr status bar's phase becomes `nemesiis target N/M` so a bulk scan
  tells you which URL it's on. Hidden when there's only one target (compact
  single-URL output stays unchanged).

## 1.90.0

- NemesIIS: **`--nemesiis` default now sweeps every technique** (universal then
  csharp), matching the `--auto` hook. Before, a bare `--nemesiis` without
  `--nemesiis-technique` only tried universal and reported "not confirmed" on
  hosts that are only reachable via csharp (worker pools on CLR v2/v1.1, missing
  aspnet_webadmin page). New sentinel `auto` is the default — pick `universal` /
  `csharp` / `page*` explicitly if you want a specific one. When combined with
  `--cmd`, `auto` resolves to `universal` automatically (the temp exec mode has no
  csharp payload). The verdict line names which technique landed and the suggested
  exploit command carries the right flags for that technique.

## 1.89.0

- NemesIIS: **`--auto` and `--full` now sweep both techniques (universal + csharp)**
  in that order, stopping at the first confirmed hit. Previously only the universal
  (VB WinSxS) technique ran under auto; a target vulnerable only through C# (worker
  pool on CLR v2/v1.1, or missing/broken aspnet_webadmin page) looked clean. Cost:
  `--auto` = 7 universal + 1 csharp = **8 requests** per IIS host; `--full` = full
  universal (~60) + full csharp (6) = **~66 requests** per IIS host. The verdict
  line and the suggested exploit command now report which technique landed.
- NemesIIS: fixed a ~5% flake in `TestNemesBuildCmdline` where a random `errFile`
  that happened to start with `e` matched a bare `%TEMP%\e` substring. Legacy
  patterns are now anchored past the single-char name (e.g. `%TEMP%\e &`).

## 1.88.0

- NemesIIS: **`csharp` injection technique** — a 4th technique, alongside universal
  / page-cookieless / page. Instead of a WinSxS VB page, it targets the
  `DefaultWsdlHelpGenerator.aspx` shipped with every .NET Framework install under
  `C:\Windows\Microsoft.NET\Framework[64]\<v1.1.4322|v2.0.50727|v4.0.30319>\Config\`
  — 6 built-in landing pages that compile as C#. The C# `#line` pragma opens with
  an ASCII quote that is illegal in Windows filenames, so the payload sends
  `%2522` (double-encoded quote); the first HTTP decode yields `%22`, the compiler
  does its own decode and the real `"` closes the literal. After that U+2028
  terminates the line and `#warning` ends the file. Useful on hosts where the
  WinSxS webadmin page is missing or compiling as something else, and on worker
  pools whose current CLR is v2 or v1.1 (where the VB WinSxS trick does not apply).
- NemesIIS: **`stage` exec mode** — fire-and-forget via
  `WScript.Shell.Run(cmd, 0, False)`. The request returns immediately (no wait);
  captures no output. Built for reverse-shell callers, PowerShell stagers, and
  droppers whose output flows back through your own listener rather than HTTP.

## 1.87.0

- NemesIIS: **`psi` exec mode** — single-request RCE that captures BOTH stdout and
  stderr without leaving a disk artifact. Body = stdout + `0x01` + stderr (byte
  0x01 never appears in normal cmd output, so the client splits cleanly). Fills
  the gap between `temp` (two requests, uses `%TEMP%`, captures stderr) and
  `shell` (one request, no disk, stdout only).
- NemesIIS: **`--nemesiis-shell` interactive REPL**. Opens a persistent prompt
  against one target; the first command sweeps the full candidate list to find a
  working landing page, every subsequent command reuses it. That drops per-command
  cost from ~60 requests to **1 request** (shell/psi modes) or 2 (temp mode).
  Built-in commands: `/landing` (show the cached winsxs path), `/exit`.
  Honours `--nemesiis-exec` and `--nemesiis-url-style`.

## 1.86.0

- NemesIIS: **WAF URL-shape variants** (`--nemesiis-url-style`). A WAF that regexes
  on the literal `Windows/WinSxS/` is bypassable because HTTP.sys canonicalises path
  casing and backslash separators server-side, so the request still lands. Four
  styles — `plain` (default), `case` (`WiNdOwS/WiNsXs/`), `backslash`
  (`Windows\WinSxS\`), `combo` (both) — plus `sweep`, which tries every style per
  candidate for 4× requests but one-shot bypass against unknown filters.
- NemesIIS status bar: now shows the proper landing-page family (`webadmin` /
  `pswa` / `rdweb` / `sfn-pswa` / `sfn-rdweb`) and the queue position
  `[N/total]` — so a long sweep is readable instead of a repeating "universal".
  Also shows the URL-style tag under `sweep`.

## 1.85.0

- NemesIIS: **per-run randomised on-wire identifiers** to defeat static signatures.
  The public PoCs hardcode `NEMESIIS-RCE` / `NEMESIIS-END` / `X-NemesIIS` / `X-C` /
  `X-Cmd` / `%TEMP%\o` / `%TEMP%\e`, plus the `ssss…`/`?x` URL padding, and all of
  those strings now show up in WAF/IDS/EDR signature sets. Every run now mints a
  fresh identifier for each of them (the mechanics of the URL path, `/(X(A))/`, `...`
  traversal, `\..` PathInfo tail, stay unchanged because they are load-bearing for
  the bug). Two runs against the same target produce zero overlap on these bytes.
- NemesIIS progress: the live stderr status bar now shows a `nemesiis` phase and the
  current landing page being tried, so a long sweep (standalone or under `--auto`)
  is visibly moving instead of looking frozen.
- NemesIIS standalone output starts with a blank line after the banner, matching
  the rest of the tool's modes.

## 1.84.0

- NemesIIS (CVE-2026-142748) module hardened with techniques from the public PoCs:
  - **Two-channel check.** The marker is now written to the body in two halves
    (`NEMESIIS-R` + `CE:`, so a URL-echoing error page can never forge it) AND the
    nonce is set as an `X-NemesIIS` response header, a second channel that confirms
    the hit even when a front end or proxy rewrites the response body. Matches the
    canonical PoC / Nuclei structure.
  - **Extra landing pages.** Beyond `aspnet_webadmin/default.aspx`, the standalone and
    `--full` sweeps now also try the PowerShell Web Access and RD Web Access pages
    (`logon.aspx`, `Logon.aspx`, `RDP.aspx`, `files.aspx`, `Browser.aspx`) for Windows
    Server 2012 R2 / 2016 / 2019 / 2022, including their 8.3 short-name aliases. Server
    2012 R2 gets no patch for this CVE and the webadmin page does not serve there, so
    these are the route for that class of host.
  - **Single-request exec mode.** `--nemesiis-exec shell` runs the command in one
    request via `WScript.Shell.Exec`, reflecting stdout straight in the response body,
    with no `%TEMP%` disk artifacts (useful when `%TEMP%` is not writable or file
    writes are watched). The default `temp` mode keeps the two-request flow that also
    captures stderr.

## 1.83.0

- New module `nemesiis.go` for **CVE-2026-142748 (NemesIIS)**, the unauthenticated
  IIS + ASP.NET Framework RCE (Searchlight Cyber / VulnCheck; fixed in the 2026-12-08
  Patch Tuesday). `--nemesiis <url>` validates the flaw by making the target
  compile+run an injected VB payload that echoes a random marker and its machine
  name (benign check); add `--cmd "<command>"` to run a command through the same
  primitive (output read back via `%TEMP%`, as the `w3wp.exe` app-pool identity).
  The byte-exact exploit path (`/(X(A))/` cookieless + `...` traversal into the
  WinSxS `aspnet_webadmin` page) is sent over a raw socket. Universal, page-cookieless
  and page techniques are supported (`--nemesiis-technique`), with knobs
  `--nemesiis-winsxs`, `--nemesiis-page`, `--nemesiis-base-path`, `--nemesiis-dots`
  and `--nemesiis-max-segment`. Under `--auto`/`--full` the **check** runs
  automatically once per IIS host (quiet unless vulnerable; `--auto` tries the
  confirmed candidate head, `--full` the whole WinSxS list). AUTHORISED TARGETS ONLY.

## 1.82.3

- Recover directory candidates through exact same-origin slash redirects when
  slash-terminated requests are inconclusive. Random controls reject generic
  slash redirects. Discovery prints its entry count and queued paths.

## 1.82.2 (2026-11-27)

Directory wordlist progress shows completed entries, the URL and the recent
HTTP attempt rate in req/s. The rate uses a one-second sampling window.

## 1.82.1

The live footer shows HTTP attempts started and their rate over the last three
seconds. The directory wordlist counter tracks completed entries.

## 1.81.8 (2026-11-03)

- Preserve extension characters found only by the dot-qualified oracle sensor,
  allowing those profiles to complete extension enumeration without weakening
  the catch-all guard.
- Normalize and validate scan directory URLs before deduplication. Ambiguous
  targets containing a query or fragment are rejected instead of constructing
  probes against a different resource.
- Validate configured headers and cookies before opening output files; malformed
  cookies are no longer silently omitted from authenticated scans.
- Reject negative retry delays and unrepresentable rate, timeout and scan-budget
  values instead of allowing duration overflow or an accidental no-op limiter.

## 1.81.7 (2026-10-28)

- Group active preset options as `auto [mode, mode, ...]` or
  `full [mode, mode, ...]`, keeping the summary on one logical line.

## 1.81.6 (2026-10-28)

- Long-name recovery rejects HTTP 429, 502, 503 and 504 as existence evidence.
- Status and response-distance recovery also reject baselines contaminated by
  these infrastructure errors, including errors seen during baseline escalation.
  A gateway timeout must not promote a wordlist guess to a recovered name.

## 1.81.5 (2026-10-28)

- Validate URL-list input before opening output files, preserving previous results
  when target input is missing, empty or unreadable.
- Metadata-only requests drain at most 64 KiB before closing the response, avoiding
  full downloads of large bodies while retaining connection reuse for small ones.
  Content-based probes retain their existing body limits.

## 1.81.4 (2026-10-28)

- Keep active modes on one logical line, letting the terminal wrap only when
  needed instead of imposing a fixed width.

## 1.81.3 (2026-10-28)

- Compact console fingerprint with actionable signals retained; `-v 1` shows all
  checks, including inconclusive results.
- Short-name rows use brief group-match and filtered-candidate labels with a
  shared explanation. Detailed provenance remains available with `-v 1`.
- Active modes wrap across lines; empty crawl summaries are hidden in the default
  human view, while crawl errors and structured records remain visible.

## 1.81.2 (2026-10-28)

- CSV export now preserves quotes, backslashes, commas and multiline values using
  standard CSV escaping. Column names and ordering remain unchanged.
- Output-path validation detects the same new file reached through directory
  symlinks, preventing result and candidate exports from sharing a destination.

## 1.81.1 (2026-10-28)

- Updated Go dependencies and raised the build requirement to Go 1.26.10.
- Retry delays are capped at 30 seconds and stop when the request is canceled.
- URL files and stdin share consistent parsing; read failures reject partial lists.
- Empty target lists produce an error instead of a successful scan summary.
- Response-distance comparison skips shared prefixes and suffixes to reduce work.

## 1.81.0

- **Express route-auth bypass on Windows.** With authentication mounted
  on `/private` before `express.static(root)`, the canonical JSON/DLL requests
  returned 401 while both `private::$INDEX_ALLOCATION/<file>` and
  `private:$I30:$INDEX_ALLOCATION/<file>` returned the exact protected bytes.
  Raw and percent-encoded forms reproduced; missing-directory and missing-child
  controls stayed 404.
- Confirmed on Express 5.2.1 (`serve-static` 2.2.1 / `send` 1.2.1) and Express
  4.21.2 (`serve-static` 1.16.2 / `send` 0.19.0), Node.js 22.23.2, Windows NTFS.
  Go's standard `http.FileServer` was a negative cross-language control.
- **`--auto`/`--full` integration.** When a sensitive long name has been
  recovered and a non-IIS `--retrieve-base` is available, Shortscan now tries
  the two directory-index namespace spellings after the guarded 8.3 read. Every
  read requires a random same-extension child control to fail and reports only
  proven bytes as `[INDEX-READ/CRITICAL]`.
- `serve-index` 1.9.1 additionally turned the namespace into a full-LFN listing
  and child-read primitive behind a canonical directory deny.

## 1.80.1

- **WebDAV property-database retrieval.** A controlled shared-NTFS lab showed
  that IIS's `webdav_simple_prop` provider creates a Hidden+System
  `properties.dav`, while Node `serve-static` 2.2.1 returns the exact file through
  `PROPER~1.DAV`. A case-insensitive canonical-name deny returned 404 for
  `properties.dav`; the alias still returned 200 and the byte-identical database,
  including a synthetic secret marker and internal URL. A nonexistent alias stayed
  404.
- `--auto`/`--full` now classify a resolved `properties.dav` as high-value and use
  the existing `--retrieve-base` alias-plus-negative-control path to save it.
  UTF-16LE WebDAV property stores are identified explicitly instead of appearing
  as generic binary data.
- This is a cross-stack composition, not a default-IIS-only vulnerability. It
  requires WebDAV custom properties and another Windows static tier sharing the
  NTFS content root.

## 1.80

- Documents how chunked request bodies bypass IIS
  `maxAllowedContentLength`, including a same-payload WebDAV write at the default
  30,000,000-byte limit.
- Documents how ASP.NET `maxRequestLength` can be bypassed inside IIS's
  49,152-byte pre-read window when the request is chunked.
- Documents how `VaryByParam="*"` omits `Request.Files` from the System.Web
  OutputCache key whenever a multipart POST also has a normal form field.
- Documents how `CustomErrorModule` File mode reads a custom error body
  outside the file's URL-scoped authentication policy; direct anonymous access
  is 401 while an anonymous 404 returns the protected bytes.
- Also retains a regression/composition test for IIS `scanHeaders` and
  FastCGI header namespaces. The behavior is real, but its root class has public
  IIS/CGI prior art and is not counted as a new vulnerability.
- These are laboratory research probes, not automatic reconnaissance. `--auto`
  intentionally does not send state-changing uploads, oversized bodies, or
  application-significant authentication headers.

## 1.79

- **ASP.NET/NuGet manifest profile.** `--auto`/`--full` now recognize canonical
  project-root names that IIS normally request-filters: `AjaxControlToolkit.config`,
  `AppSettings.config`, `packages.config`, `web.config`, and `Global.asax`. This
  fixes the ambiguous `PACKAG~1.CON` guess: the conventional NuGet file is
  `packages.config`, not `package.config`.
- **Blocked manifest to readable sibling.** An inferred manifest stem is kept in a
  quarantined per-scan evidence store. It may generate only a bounded set of
  readable sibling candidates, such as `AppSettings.Production.txt` and
  `AppSettings-backup.txt`; every candidate must independently pass the selected
  HTTP oracle before it is reported. The blocked manifest itself remains marked
  `candidate, not confirmed`, with no invented ordinal.
- **Controlled content proof.** When a manifest-derived sibling is confirmed,
  automatic modes issue an exact GET and a random same-extension negative control.
  Non-empty bytes are reported as `[MANIFEST-SIBLING-READ]` and saved under
  `--loot-dir`; soft-404/serve-everything responses are rejected. Secret/config
  markers raise the result to `high`.
- Controlled IIS 10 validation recovered and saved `AppSettings-backup.txt` from
  an otherwise unresolved `APPSET~3.TXT`, while the same scan retained honest
  inference labels for `.config`/`.asax`. This improves enumeration and turns a
  publicly served backup sibling into a data-read proof; it is not a bypass that
  makes default IIS serve protected `.config` files.

## 1.78

- **Guarded cross-stack retrieval is now part of `--auto`/`--full`.** Every confirmed 8.3 alias is offered
  to the guarded retrieval chain. Single-stack IIS is skipped; a mixed-stack
  origin or an explicit `--retrieve-base` is tested with a random same-shape
  negative alias before any bytes are reported or saved.
- When the operator did not provide `--retrieve-stream`, automatic mode also
  probes the single well-known `Zone.Identifier` (Mark-of-the-Web) stream. This
  is a bounded known-name check, not ADS enumeration, and uses a negative alias
  carrying the identical `:Zone.Identifier:$DATA` suffix.
- Explicit streams still win: `--auto --retrieve-stream NAME` keeps only the
  operator-supplied stream list and now parses without requiring a redundant
  `--retrieve` flag.

## 1.77

- **Node/Express cross-stack retrieval is now lab-confirmed.** On Windows ARM64,
  `serve-static` 2.2.1 served `CONFID~1.TXT` with the exact bytes of
  `ConfidentialReportNode.txt`, while IIS 10 over the same directory returned 404.0.
  A fake same-shape alias returned 404. The end-to-end `--retrieve-base` run enumerated
  the alias through IIS and saved the 33-byte canary through the Node tier; the saved
  SHA-256 matched the source file.
- **Known named-ADS retrieval.** Repeat `--retrieve-stream NAME` with `--retrieve` to
  test a known NTFS alternate data stream through the selected retrieval tier, for
  example `--retrieve-stream Zone.Identifier`. Shortscan requests
  `SHORT~1.EXT:NAME:$DATA`, mirrors that exact suffix on a random same-shape negative
  alias, caps/sanitises loot, and saves each proven stream separately. It never guesses
  or enumerates unknown stream names.
- The lab confirmed both `ConfidentialReportNode.txt:hidden.txt` and
  `CONFID~1.TXT:hidden.txt` through `serve-static` 2.2.1, while IIS blocked the ADS URL.
  This is a mixed-stack deployment condition, not a claim that default IIS alone serves
  the data; nginx and Java remain untested, while Kestrel is covered separately below.
- **Same-vendor Kestrel control.** ASP.NET Core 10.0.12 with default
  `ServeUnknownFileTypes=false` resolved `CONFID~1.TXT` to the LFN and served its
  bytes. In an extension matrix, `QuarterlyPayrollExport2026.xlsx` was retrievable
  as `QUARTE~1.XLS`, while a fake alias and unmapped `.CON/.JSO/.PEM/.BAK/.ASP`
  aliases remained 404. Kestrel blocked named/default ADS even when unknown file
  types were enabled.
- With the non-default `ServeUnknownFileTypes=true`, the same controlled run
  retrieved 7/7 aliases including `.config`, `.json`, `.pem`, `.bak` and `.aspx`
  source canaries. Microsoft documents this toggle as a security risk; Shortscan
  reports what the selected tier actually serves rather than assuming it is set.

## 1.76

- **Header-signature ShortName enumeration.** Under `--auto`/`--full`, after all
  status oracles fail, Shortscan now calibrates categorical response metadata such as
  `Content-Type`, `Allow`, `DAV`, authentication and ASP.NET headers. It requires four
  agreeing same-shape negative controls, rejects a `~0` catch-all and repeats every
  positive tilde before trusting the signal. `Content-Length` and `Location` are excluded
  because IIS error pages can echo the requested path.
- Unlike the existing PROPFIND body fallback, the new oracle feeds character discovery
  and recursive ShortName enumeration. In the IIS 10 lab, a reverse proxy forced every
  response to `404` while preserving origin headers: the ordinary scan returned
  `Vulnerable: No`; v1.76 recovered all three ground-truth aliases (`BODY~1.ASP`,
  `ECHO~1.ASP`, `VERYLO~1.TXT`) with no extra aliases.
- Fingerprint and structured status output now run after every fallback. This removes the
  contradictory `8.3 oracle: no` followed by `Vulnerable: Yes` that alternate oracles could
  previously produce. JSON/NDJSON status records expose `oracle`, `method`, and
  `probesuffix`, so automation can distinguish `header-signature` from the classic status
  oracle.

## 1.45

- **Per-extension method-magic validation (best of both worlds).** Method-magic reads a `405`
  from the invalid-method probe as "this resource exists". But some servers/WAFs — and ASP.NET
  extensionless routing — answer `405` to the invalid method for *anything*, so wordlist
  guesses got "confirmed" even though a real GET returns `404` (recovered names that don't
  exist). Rather than the blunt v1.44 whole-oracle downgrade (which lost hidden-file detection
  everywhere it triggered), each `405` is now checked against a **same-extension baseline**
  probed the same way. Because the baseline is per-extension, a requestFiltering-hidden file
  (GET `404`, `_` `405`) is still recovered in the dimensions where `405` is real (e.g. a
  `/bin/*.dll` on a host that only 405s extensionless paths), and false positives are dropped
  only in the exact dimension where the host is 405-for-everything. A non-distinctive `405`
  falls back to the GET-status differential, which still catches served / auth-walled files.

## 1.44

- **Extension-dimension catch-all guard.** The 1.43 guard covered the file part, but a server
  can enumerate real name prefixes yet still answer the wildcard for *any extension character*,
  exploding into hundreds of never-resolving `ASPNET~1.A / .AA / .AAA …` variants (`1/466
  resolved`). Shortscan now drops extension exploration when >90% of the character set matches
  as valid extension characters, keeping the real extensionless names.

## 1.43

Three false-positive fixes, all aimed at catch-all / soft-404 / serve-everything front ends:

- **`--retrieve` now percent-encodes the 8.3 alias.** A raw URL-significant byte in a name —
  most dangerously `#` — corrupted the request: `#~2` became a fragment, so the GET silently
  fetched the **directory root** (IIS's `iisstart` welcome page) and the retrieve reported
  those 703 bytes as a high-severity `[8.3-RETRIEVAL]` disclosure. The alias is now built
  through `net/url`, so it targets the literal file (a trailing `::$DATA`/`::$INDEX_ALLOCATION`
  token still survives unescaped).
- **`--mutate-ext` gained a catch-all guard.** It reported *any* `2xx` on `<file>.bak` /
  `.old` / `~` etc. as a "mutation hit"; on a server that answers 200 to everything that meant
  a wall of false hits. It now first probes one impossible sibling extension and bails if that
  also serves.
- **Enumeration is suppressed on catch-all servers.** If the 8.3 character oracle matches an
  implausible fraction (>90%) of the character set as valid first characters, the server is
  answering the wildcard probe for anything — full enumeration would emit hundreds of
  never-resolving garbage short names (`0/133 resolved`). Shortscan now stops with a clear
  warning instead (and saves the wasted requests).

## 1.42

- **`--maxtime` now defaults to `0` (no limit).** In 1.41 it defaulted to 300s and — because
  a single top-level URL's budget covers its *entire* `-r` recursion — a deep scan could hit
  the limit partway through, drop the still-queued sibling directories, and print a clean
  `Finished!` as if it had completed. It now runs to completion by default, and when a limit
  *is* set and trips, it prints how many queued paths were skipped instead of hiding it.

## 1.41

- **`--parallel N`** scans several URLs at once (default 10) in **every** output mode. Each
  URL is an independent scan — its own `visited` map and its own recovery knowledge
  (`siblingStems`/`references` are per-scan) — while the shared global caches
  (status/distance/allow-copy/translate/fingerprint/single-stack) stay mutex-guarded.
- **Lean per-host bulk view.** With several hosts in flight, human output is buffered and
  flushed as one contiguous block the moment each scan finishes (so blocks appear in
  completion order and never interleave line-by-line), and each block is rendered **compact**:
  a one-line header `──── <url> ─── VULNERABLE · <oracle>` (or `not vulnerable`), the whole
  fingerprint condensed to one line (`IIS 10.0 · ASP.NET · 8.3:yes · single-stack · DAV:no`),
  then the real findings (SHORTNAMES, disclosures, WebDAV lifts) indented underneath — the
  section rules, `Active:`/`Running:` lines and negative `[REF-CRAWL]`/`[WEBDAV]` chatter are
  dropped. The status bar meanwhile shows an aggregate `[<done>/<total> hosts]` count. A
  **single** host (or `--parallel 1`) keeps the full detailed block as before. `-o json`/`ndjson`
  stream unbuffered because each record already carries its own `url`/`baseurl`. Three `-race`
  regression tests cover the shared globals and the no-interleave guarantee.
- **`--maxtime SECONDS`** is a soft time budget for each top-level URL's whole scan —
  **including its `-r` recursion** — before it stops and moves on. It defaults to `0`
  (**no limit**), because a recursive scan legitimately visits many directories and must
  never be cut short silently; it's opt-in for bulk/`--parallel` runs where one slow or
  tarpit host would otherwise stall the queue. When it does trip, it prints how many queued
  paths it skipped rather than a misleading `Finished!`. In-flight requests are still bounded
  by `-t`.
- **stdin input**: with no positional URL and a piped stdin, newline-delimited URLs are read
  from it — `cat urls.txt | shortscan -o json --parallel 10`. Blank lines and `#` comments
  are skipped.
- **`--auto` is slimmer**: it no longer sweeps the ASP.NET reserved folders
  (`/bin`, `App_Code`, `App_Data`) through `::$INDEX_ALLOCATION` by default. Add `-i`
  (`--auto -i`) to turn the sweep on, or use `--full` for the complete reserved-folder set.
  `--auto`/`--full` now also auto-enable `--fingerprint`.
- **`--fingerprint`** is a conservative per-host stack fingerprint beyond the `Server`
  header: IIS version/sc-substatus from detailed errors, `::$INDEX_ALLOCATION`/cookieless
  routing signals classified without claiming content read, ambiguous mixed/non-IIS front
  ends flagged, WebDAV methods listed as advertised-only, and Allow/COPY confirmed only with
  paired controls. Its probes run concurrently, and a same-origin `--retrieve` is skipped
  when the host is confirmed single-stack IIS (retrieval is a cross-stack-only read).
- **`--custom-sfn SHORTNAME`** is the read complement to `--exact-short`'s existence probe:
  give a custom 8.3 alias **without** `~<digit>` (e.g. `SRC47.TXT`, `DATA47`, `RCFG~A.TXT`)
  plus a base URL, and it GETs the alias — guarded by a random same-extension control — to
  disclose and save the request-filtered file it resolves to. A non-`~digit` alias escapes
  `iiscore!CheckIfShortFileName`, whose 404.0 canonical-mismatch fires only on tilde+digit.
  The alias must already exist on disk (set via `SetFileShortName`; not remotely plantable).
  Standalone by default; with `--auto`/`--full`/`-r` the aliases are probed at every scanned
  directory. Loot lands under `--loot-dir`.
- **`-a allow-copy`** promotes the read-only WebDAV `PROPFIND`/`COPY-in-Allow` differential
  to a first-class autocomplete oracle, for hosts where GET-status is muddied.
- **Live status bar** on stderr — spinner, phase, `[done/total]` queue, request rate and
  found count — auto-disabled when output is redirected, piped, `--quiet`, or non-human, so
  scripted runs stay byte-for-byte identical.
- **Faster start**: the HTTP idle-connection pool is sized to `-c` (killing per-request TLS
  handshakes) and the character-discovery stage runs concurrently, cutting time-to-first-result.
- **Flag names**: `--full-url` (was `--fullurl`), `--is-vuln` (was `--isvuln`), and the
  relax/recurse pair is now `-X`/`--relax` and `-R`/`--backwards-recurse` (`-r` is forward
  `--recurse`). A new ASCII-art banner carries the version.

## 1.29.2

- Fixed `-i`/`--auto` source-probe URL joining after `::$INDEX_ALLOCATION`: `/bin` and a recovered child now retain their segment boundary (`/bin/file`) instead of becoming `/binfile`. A focused regression covers `DefaultWsdlHelpGenerator.compiled` and nested `App_Data` paths.

## 1.29.1

- `--exact-short` accepts ordinary `PREFIX~N.EXT` aliases and custom 8.3 candidates such as `SRC47.TXT`, `DATA47`, and `RCFG~A.TXT`. Custom candidates use the direct profile because the late profiles specifically materialize `~N` between the native and managed parser stages.
- `--exact-short-method auto` tries `HEAD`, `OPTIONS`, and `TRACE` in that order for each applicable profile. Every method remains bodyless and must produce a stable candidate/control differential in two full rounds. In the IIS 10 default lab, `HEAD` was `404/404`, while `OPTIONS` confirmed the exact automatic alias as `404/200`; `TRACE` remains a final read-only fallback.
- Structured output separates `aliasverified` from `lfnassociationverified`. A remote differential can verify that an exact alias-like path is special, but it cannot by itself prove which LFN owns that alias. `customsfncandidate` and `canonicalguardbypasscandidate` are therefore candidate labels, not claims of a successful content read.
- `--bitmap-profile DIRECTORY_URL` uses paired `PROPFIND Depth:0` capability controls for `::$INDEX_ALLOCATION`, `::$BITMAP`, and `:$I30:$BITMAP`. It reports `resident-directory-index`, `materialized-directory-index`, or `inconclusive`; it never sends `COPY` or another mutating method.
- `--auto` now invokes that profile only after a calibrated WebDAV capability baseline is available. It is capped at six directories per scan block (`--full`: 24), caches an unavailable origin, skips ADS paths and prioritizes materialized-index directories when `--recurse` is active. It does not guess custom SFNs: custom short-name candidates remain explicit because a normal 8.3 LFN cannot be distinguished from alternate metadata without outside evidence.
- `$BITMAP` is a historical high-water signal, not a current child counter. In the controlled NTFS lab, a directory expanded to 512 children retained `$BITMAP` and a 262,144-byte `$INDEX_ALLOCATION` after 511 children were deleted and after the directory was renamed. Deleting and recreating the directory reset it to a resident index. Long generated names materialized at 3 children in that fixture, while compact 8.3 names needed 8, proving that the threshold depends on index-entry shape.

Examples:

```text
shortscan http://127.0.0.1/sample/ \
  --exact-short RCFG~A.TXT --exact-short SRC47.TXT \
  --exact-short-method auto --exact-short-profile auto

shortscan --bitmap-profile \
  http://127.0.0.1/application/LargeDirectory/
```

The `$BITMAP` profile requires a configuration-dependent WebDAV capability oracle: stable `405` controls without `COPY`, and `COPY` appearing only for a resolving resource. If that baseline is absent, the result is inconclusive rather than guessed from status.

## 1.27

- Protected-folder index scans no longer try to verify reconstructed LFNs inside the ADS namespace. Shortscan builds a canonical cookieless split-join URL, sends `HEAD`, rejects catch-all 200 responses with two random same-extension siblings, repeats the candidate, and performs a single GET only after confirmation. This works in explicit `-i` and the reserved-folder sweep in `--auto`/`--full`.
- The behavior was validated with matched IIS 10 cells: both enumerate `QUARTE~1.JSO` and `DATABA~1.TXT` inside `App_Data`; only the cell with aggressive cookieless removal restored serves the reconstructed JSON/TXT. The control enumerates the aliases but recovers no LFN or content.
- `--probe-oracle translate` pins `GET` plus `Translate: f` and uses the same two-control + repeat discipline. In the IIS 10 lab, existing ASPX/static files returned 401 while same-extension misses returned 404. This is an existence oracle, not source disclosure. A server that ignores `Translate` may process the GET normally, so the mode is opt-in.
- `--fingerprint` parses detailed IIS substatus/module signals, distinguishes ADS namespace reachability from content read, treats mixed/non-IIS banners as ambiguous, and reports WebDAV methods as advertised-only. Allow/COPY is marked available only after the full positive/negative differential; no mutating method is sent.
- Source-disclosure output is emitted before `Finished!`, and `--auto/--full` now run the same post-enumeration source chain that explicit `-i` already used.

Example: enumerate and retrieve a confirmed `App_Data` LFN only when the split-join is actually live:

```text
shortscan https://example.test/App_Data -i \
  -w appdata.rainbow --autocomplete method --full-url
```

Example: use the `Translate: f` status boundary to verify a known collision group:

```text
shortscan https://example.test/ \
  --probe-candidates --probe-short 'SRCPAG~1.ASP' \
  --probe-oracle translate -w names.txt
```

## 1.26

- `--probe-oracle allow-copy` pins the probe to `PROPFIND` with `Depth: 0` and `Cache-Control: no-cache`. `--probe-method`, `--probe-status` and `--probe-body-limit` do not determine a match in this mode.
- A hit must be `405` with `COPY`; two random siblings of the same extension and suffix must be stable `405` responses without `COPY`. After removing `COPY`, every other method in `Allow` must agree. The candidate and controls are then repeated before the result is promoted.
- The mode can verify long-name guesses when status and body are otherwise identical, confirm an exact 8.3 ordinal, and carry a calibrated suffix such as `::$INDEX_ALLOCATION`, `::$BITMAP`, or a named ADS like `:Zone.Identifier:$DATA`. It does not disclose file bytes or enumerate unknown long-name/stream-name characters by itself.
- Confirmed in a controlled IIS 10 lab where anonymous PROPFIND was enabled and the WebDAV handler was removed while `WebDAVModule` remained active. Removing both the handler and module at the application root killed the signal; setting `allowAnonymousPropfind=false` at the site level also removed `COPY` from existing and missing paths. This is a configuration-dependent discovery primitive, not a claim that every IIS/WebDAV site is affected.
- No mutating WebDAV method is issued. The tool only inspects the `Allow` header returned to `PROPFIND`.

## 1.19

- `--webdav` turns a common misconfiguration into full-name recovery. The 8.3 tilde oracle is information-bounded to six prefix + three extension characters, and a patched IIS refuses to serve the alias, so `SECRET~1.ASP` rarely resolves on its own. But when the target announces WebDAV — the module is installed on many legacy/collab/file-serving IIS hosts — an anonymous `PROPFIND Depth:1` on an *allowed* directory returns the full long names of its immediate children as `displayname`/`href`.
- It flags the **hidden-name disclosure**: `PROPFIND` on the parent lists children that requestFiltering hides from a direct `GET` — `web.config`, `/bin`, `App_Data`, `*.bak`/`*.old`/`*.config` — so their names leak even where directory browsing is off. Each recovered name is joined back to the confirmed 8.3 alias it resolves (`AdministratorNotes.txt ← ADMINI~1.TXT`).
- Honest bounds: `Depth:1` is one directory level (`Depth:infinity` is 403 by default), a `PROPFIND` aimed straight at a hidden segment is itself 404, and the *content* of a blocked-extension file stays blocked — this recovers **names**, not blocked content. The technique is WebDAV listing (prior art); the value is first-class integration with the 8.3 scan. Live-confirmed on patched Windows 11 / IIS 10 + WebDAV.
- **1.19.1** fixes the confirmation-status column: in method-magic autocomplete the probe verb is invalid, so IIS answers `405` for *every* file that exists — that is the existence oracle, not the resource's reachability. The recovered name now shows its real `GET` status, so an openly served file reads `200` (and a protected one its true `401`/`403`/`404`), not a misleading `405`. This also makes the column meaningful for telling a servable name from a name that is merely known-to-exist-but-blocked.

## 1.17

- `--bypass-probe` is a single read-only detector for the whole cookieless "managed-only" native access-control bypass family. Point it at a managed endpoint (`.aspx`/`.asmx`/`.ashx`) to probe it directly, or at a directory to scan first and then probe every endpoint the scan resolves. It splices the token before every path segment (nested apps only blind at one insertion point), and confirms a bypass only when a managed-only form executes the real resource, resolves it distinctly from a non-existent sibling, the canonical form stays blocked, and the invalid lowercase-tag control never executes.
- The differential is classified by baseline status: `401` → native authentication (resource runs anonymously); `403` → ipSecurity (403.503) / require-SSL (403.4) / app-pool isolation (403.18); `404` → requestFiltering. Managed `<authorization>` runs after `RewritePath` and is explicitly not bypassed.
- `--apppool-probe` and `--location-probe` are retained as compatibility aliases of `--bypass-probe`; app-pool isolation and `<location>` control bypasses are now individual classifications of the one probe.
- Confirmation status is shown next to every recovered long name (`200`/`302`/`401`/`403`), so on a real target you can see which endpoints are open, redirecting, or auth-walled. A consistent status palette (2xx green, 3xx cyan, 401/403 yellow, other 4xx/5xx red) is used across the tool, and a `500` crash is never painted as a clean bypass.
- Reliability fixes: the status-based existence oracle escalates its "missing file" baseline with extra probes before trusting an apparent hit (a small 2-probe baseline had produced a live false positive); `auto` autocomplete mode is re-resolved per host so a multi-host `--list` scan no longer inherits the first host's decision; and method-magic autocomplete falls back to a status differential for auth-gated `301/302/401/403` endpoints it would otherwise drop.

## 1.14

- Reference-derived names now calculate both Windows checksum variants, so a public name such as `PRIMAX5145` can join a hashed alias such as `PR45F4~1` without a rainbow table. Enumerated `.BR`/`.GZ` groups also derive precompressed companions such as `service-worker.js.br`; every derived path still has to pass the configured HTTP oracle.
- Repeatable `--exact-short SHORTNAME` is a standalone exact-alias probe. Since v1.29.1 it accepts every supported 8.3 basename, including custom forms without `~N`. It skips the wildcard vulnerability pre-flight, enumeration, and wordlist configuration entirely, so it remains useful when a WAF blocks `*`, `?`, or a literal `~` and never pays the cost of a large rainbow table.
- Each round sends the exact candidate and two same-length negative aliases. `--exact-short-method auto` uses bodyless `HEAD`, `OPTIONS`, then `TRACE`, stopping at the first stable differential. A result is emitted only when the candidate is stable across `--exact-short-repeats`, both controls are stable and agree, and the candidate's status/header signature differs from them. Throttling and server-error responses are rejected rather than promoted.
- `--exact-short-profile late-encoded` places one cookieless modifier at the application path boundary, splits the candidate immediately before `~N`, fully percent-encodes the managed modifier, and encodes the tilde once as `%7E`. The exact 8.3 alias is therefore absent from the wire representation and is assembled only after the two parser stages. `late` honors the selected session/tilde encodings; `direct` supplies a baseline; `auto` tries `late-encoded`, `late`, then `direct`.
- This mode reports an `alias-differential`, not a recovered long filename. It does not establish which LFN owns the observed path and does not claim a patched-build bypass. Structured output separates `aliasverified`, `lfnassociationverified`, `ordinalverified`, and custom-SFN candidate labels. Two paired controls reduce false positives, but application-specific routing still needs analyst review.
- `--tilde-encoding percent` adds the single-decode `%7E` representation; `all` now rotates through it as well.

## 1.13

- Wordlists are only parsed after the first vulnerable target is confirmed. Parsing runs in parallel with character-set discovery, and `-V` or a non-vulnerable target never loads the rainbow table.
- Plain/rainbow duplicates are merged case-insensitively, with the checksum-bearing rainbow record taking precedence.
- `--known-extensions` tries the discovered alias directly and pairs matching filename stems with common IIS/ASP.NET extensions, such as `LOGIN~1.ASP`, `LOGIN~1.aspx`, and `Login.aspx`.
- `--probe-candidates` verifies every generated candidate; `--probe-short` selects one or more collision groups through an observed short name.
- `--probe-status` accepts codes and ranges (default `200`). A status is only promoted to a hit when the same status is absent from random, same-extension baseline requests.
- The default brute profile remains constant-memory `GET + status`. For targets where an existing and missing LFN return the same status, `--probe-oracle distance` compares a bounded body against repeated same-extension controls. `--probe-method`, `--probe-suffix`, and `--probe-body-limit` describe the exact read-only profile and are included in structured output.
- Long-name recovery does not pretend to know the NTFS collision ordinal. For example, a verified `PagedList.Mvc.dll` belongs to the `PAGEDL~*.DLL` group, but an HTTP `200` alone cannot prove whether NTFS assigned it `~1` or `~2`. Human output says `ordinal unverified`; JSON/NDJSON/CSV expose `collisiongroup` and `ordinalverified`. Literal alias URLs are still probed per ordinal and are marked verified only if that exact alias path responds as a hit.
- `--candidate-output FILE` writes de-duplicated candidate URLs without probing them, ready for `httpx`, `ffuf`, or another HTTP client.
- Recovered names without an extension are queued for recursive vulnerability validation even when nginx, another reverse proxy, a rewrite, or a protected directory suppresses the usual trailing-slash redirect. Relative and absolute directory redirects are normalized as well.
- `--sibling-recovery` reuses only HTTP-confirmed long stems across matching aliases, extensions, and recursively scanned directories on the same origin. A confirmed `COMERCIAL` for `COMERC~1` can therefore seed `COMERCIAL.RAR` when `COMERC~1.RAR` is observed. Every derived path is still verified with the selected autocomplete oracle and remains a collision-group result, never an asserted `~N` mapping.
- `--crawl-references` builds a target-specific candidate set from paths in same-origin HTML, JavaScript, and CSS. The crawler is opt-in, never submits forms, and is bounded by `--crawl-max-pages`, `--crawl-max-depth`, and `--crawl-body-limit`. `--crawl-seed` supplies known pages or assets. Extracted names are only reported as recovered when the normal HTTP oracle confirms them.
- `--reference-only` skips plain/rainbow loading entirely and uses only the bounded target-specific reference set for long-name recovery. It implies `--crawl-references` and is useful when a very large rainbow would cost more than the application-specific crawl.
- Response statistics no longer buffer entire bodies in memory. Disclosure/body matching is bounded, and status/method autocomplete plus candidate probes stop after response headers. This avoids transferring a confirmed `.rar`, `.7z`, `.pfx`, or DLL merely to classify its status.

## Earlier fork enhancements

- `--rate <RPS>`: global request rate limiter (fractional values supported)
- `-d / --dir-wordlist FILE` supplies a repeatable directory-discovery wordlist.
  Before 8.3 enumeration, Shortscan probes slash-terminated paths relative to each
  supplied URL once, then queues differential hits for normal vulnerability validation.
  `-w names.txt -d dirs.txt` uses independent lists. With `--auto -w names.txt`,
  the explicit `-w` files also feed directory discovery when `-d` is omitted.
  An explicit `-d` takes precedence. `--auto` without an explicit list does not
  use the embedded recovery dictionary for directory discovery.
  Plain and rainbow lists are supported, with case-insensitive deduplication.
  Directory candidates use letters, numbers, underscores and hyphens in each path
  segment. Names starting with a dot, including `.git`, `.well-known` and `.env.local`,
  are accepted at any path depth. Relative paths such as `common/scripts` are accepted.
  Other dotted names, spaces and query syntax are skipped for discovery. Absolute URLs and parent
  traversal are excluded. Discovery respects concurrency, rate, proxy and time
  settings and runs before vulnerability checks, including on bases without 8.3.
  Random slash and bare-path controls suppress generic status and redirect responses. Distinct
  `200`, `204`, `401` and `403` responses enter the validation queue. When needed, bare paths are checked for
  a redirect to the exact same-origin slash path. Other redirects and same-status
  soft responses are skipped. `-V` skips directory discovery.
- `-w / --wordlist` is now **repeatable** (load several wordlists; duplicates are de-duped)
- Positional URLs accept `@file.txt` to load lines inline
- `-X / --relax` reports tentative matches (Jakarta/CFM/SVC stacks where every status looks like a hit)
- `--proxy <url>` + `--proxy-auth user:pass` (http/https/socks5)
- `-k / --insecure`, `--tls-min 1.0|1.1|1.2|1.3`, `--http2`
- `-A / --user-agent`, `--random-agent`
- `-b / --cookie name=value` (repeatable)
- `--retries N`, `--retry-delay MS` (exponential backoff)
- `--tilde-encoding default|percent|unicode|double|iis-unicode|all` — bypass WAFs that fingerprint `~`
- `--session-style d|x|f|a|empty|rand` — replaces hard-coded `(S(x))` cookieless tokens. `empty` uses the research-derived zero-length modifier `(S())`; the conservative default remains `(S(d))`.
- `--session-encoding literal|outer|asymmetric|asymmetric-full` — percent-encodes cookieless modifiers according to their native/managed parser roles. `outer` encodes both outer pairs; `asymmetric` keeps the first token body raw and encodes every parenthesis of the second; `asymmetric-full` percent-encodes every byte of the second modifier. The default remains `literal`.
- Case-insensitive `bin::$INDEX_ALLOCATION`
- Source-code-disclosure heuristics on resolved files (MZ, PK/ZIP, ASP/ASP.NET source, web.config, PEM, appsettings.json)
- `--output-file FILE`, `--quiet / -q`
- Embedded `dll.txt` ASP.NET wordlist for compiled-page enumeration
- New path suffixes: `.cshtml`, `.vbhtml`, `.razor`, `.svc`, `.ashx`, `.config`
- NTFS ADS variants: also probes `::$DATA`, `:$i30:$INDEX_ALLOCATION` (case variants)
- `--mutate-ext` — after every confirmed hit, also probes `.bak/.old/.orig/.swp/.txt/~/.disabled/.1/.copy/.save`
- `-o ndjson` and `-o csv` output formats
- Graceful `SIGINT` handling (Ctrl-C flushes partial state)
- Unit test suite
- `-r` now means `--recurse` (forward recursion, opt-in as of v1.16.0); `-R`/`--backwards-recurse` ascends into parent directories. The rate limiter is `--rate` (long form only)
