<p align="center">
  <img src="assets/shortscan-logo.png" alt="ShortScan logo" width="720">
</p>

<p align="center">
  <b>IIS 8.3 short filename enumeration and long-name recovery.</b>
</p>

<p align="center">
  <a href="CHANGELOG.md"><img src="https://img.shields.io/badge/version-1.96.1-1f6feb" alt="Version 1.96.1"></a>
  <a href="go.mod"><img src="https://img.shields.io/github/go-mod/go-version/thezakman/shortscan?logo=go&logoColor=white" alt="Go version"></a>
  <a href="LICENSE.md"><img src="https://img.shields.io/github/license/thezakman/shortscan" alt="License"></a>
  <a href="https://pkg.go.dev/github.com/thezakman/shortscan"><img src="https://pkg.go.dev/badge/github.com/thezakman/shortscan.svg" alt="Go Reference"></a>
  <a href="https://github.com/thezakman/shortscan/commits/main"><img src="https://img.shields.io/github/last-commit/thezakman/shortscan" alt="Last commit"></a>
  <a href="https://github.com/thezakman/shortscan/issues"><img src="https://img.shields.io/github/issues/thezakman/shortscan" alt="Open issues"></a>
  <a href="https://github.com/thezakman/shortscan/stargazers"><img src="https://img.shields.io/github/stars/thezakman/shortscan" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#installation">Installation</a> ·
  <a href="#quick-start">Quick start</a> ·
  <a href="#choosing-a-mode">Modes</a> ·
  <a href="docs/USAGE.md">Usage guide</a> ·
  <a href="CHANGELOG.md">Changelog</a>
</p>

# Shortscan

On Windows, NTFS can give a file such as `administration.aspx` a short 8.3 alias
like `ADMINI~1.ASP`. Many IIS servers answer wildcard requests differently
depending on whether a matching alias exists, which reveals those aliases one
character at a time.

Shortscan finds the aliases, then works out the **full filenames** behind them
and checks each one over HTTP. It is a rewrite and expansion by **TheZakMan** of
the original project by **bitquark**.

> [!WARNING]
> Use Shortscan only on systems you own or are authorised to test. `--auto` and
> `--full` go beyond enumeration: they also run disclosure probes, save disclosed
> files, and check each IIS host for CVE-2026-142748 by making the target execute
> a benign payload.

## Features

- **Enumeration:** finds short names through several status and response oracles,
  with controls that reject catch-all pages and unstable front ends.
- **Long-name recovery:** combines a built-in wordlist, Windows collision
  checksums, crawled references, related names, WebDAV listings and brute force.
- **Clear evidence:** confirmed names, inferred candidates and inconclusive
  signals carry different labels.
- **Security probes:** source disclosure, cookieless access-control bypass,
  request-smuggling preconditions and NemesIIS (CVE-2026-142748).
- **Built for larger scans:** parallel targets, rate limiting, retries, proxies,
  recursion, and JSON, NDJSON or CSV output.

## Installation

Requires [Go](https://go.dev/dl/) 1.26.12 or newer.

```sh
go install github.com/thezakman/shortscan/cmd/shortscan@latest
```

The binary goes to `$(go env GOPATH)/bin`, which must be in your `PATH`.

To build from source:

```sh
git clone https://github.com/thezakman/shortscan.git
cd shortscan
go build ./cmd/shortscan    # creates ./shortscan
go install ./cmd/...        # or install shortscan and its companion tools
```

## Quick start

```sh
shortscan https://www.example.org/
```

Example output, from a local test server that simulates IIS:

```text
URL: http://127.0.0.1:18099/
Running: Microsoft-IIS/10.0
Active: wordlist (default)
Vulnerable: Yes!  (status oracle)

[SHORTNAMES] 3/12 resolved to full name
ADMINI~1             ADMINI?
ADMINI~1.ASP         ADMINISTRATION.ASPX (200) [group match]
BACKUP~1             BACKUP?
BACKUP~1.ZIP         BACKUP?.ZIP?
DEFAUL~1             DEFAUL?
DEFAUL~1.ASP         DEFAULT.ASPX (200) [group match]
GLOBAL~1             GLOBAL?
GLOBAL~1.ASA         Global.asax? [candidate; filtered]
LOGIN~1              LOGIN
LOGIN~1.ASP          LOGIN.ASPX (200) [group match]
WEB~1                WEB
WEB~1.CON            web.config? [candidate; filtered]
```

| Output | Meaning |
| --- | --- |
| `LOGIN.ASPX (200)` | Full name confirmed over HTTP, with its status code |
| `BACKUP?.ZIP?` | The alias exists, but the rest of the name is unknown |
| `[group match]` | The name fits the alias group; the exact `~N` is not proven |
| `[candidate; filtered]` | Likely name, not confirmed because IIS filters direct requests |

## Choosing a mode

| Goal | Command |
| --- | --- |
| Only check whether the target is vulnerable | `shortscan -V URL` |
| Enumerate and recover names with the built-in wordlist | `shortscan URL` |
| Try every applicable technique, cheapest first | `shortscan --auto URL` |
| Run everything, even after a name is found (heavy) | `shortscan --full URL` |
| Also scan discovered subdirectories | `shortscan -r URL` |
| Identify the server stack | `shortscan --fingerprint URL` |

### Common tasks

```sh
# Your own wordlists: -w for filenames, -d for directories
shortscan -w names.txt -d dirs.txt https://www.example.org/

# Many targets, with a time budget per target
shortscan -l hosts.txt --parallel 10 --maxtime 300

# Targets from stdin, structured results to a file
cat hosts.txt | shortscan -o ndjson --output-file results.ndjson

# Slower scan through an intercepting proxy
shortscan --rate 5 -c 2 --proxy http://127.0.0.1:8080 https://www.example.org/

# Authenticated scan
shortscan -H 'Authorization: Bearer TOKEN' -b 'session=VALUE' https://www.example.org/
```

> [!NOTE]
> TLS certificates are **not** verified by default. Pass `--insecure=false` to
> verify them.

### Recovering more names

`--auto` enables these when they apply. Use them on their own for a narrower scan.

| Option | What it does |
| --- | --- |
| `--known-extensions` | Tries common full extensions, such as `.ASP` to `.aspx` |
| `--crawl-references` | Collects candidate names from the site's HTML, JavaScript and CSS |
| `--sibling-recovery` | Reuses confirmed names for related aliases and extensions |
| `--webdav` | Reads full names from WebDAV directory listings |
| `--collision-ancestry` | Rebuilds names behind checksum-based aliases |
| `--tilde-continuation` | Recovers long names that contain a literal `~1`, `~2` and so on |
| `--brute` | Brute-forces the characters missing from the alias |

### Security probes

Several of these run on their own under `--auto`/`--full` (quiet, each gated on
its own precondition, silent unless they find something), so you rarely enable
them by hand. The rest stay opt-in.

| Option | What it checks | Under `--auto`/`--full`? |
| --- | --- | --- |
| `--nemesiis` | NemesIIS (CVE-2026-142748), unauthenticated RCE in IIS + ASP.NET Framework | Yes, once per IIS host (benign check only; `--cmd` runs a command and stays manual) |
| `--source-probe` | ASP.NET source disclosure (CVE-2023-36899) | Yes, for names recovered inside protected .NET folders |
| `--retrieve` | Files served through their 8.3 alias by a non-IIS front end | Yes, when a non-IIS `--retrieve-base` is reachable |
| `--desync-probe` | HTTP request-smuggling preconditions | Yes, once per host |
| `--pathinfo-probe URL` | Handlers that may use `PathInfo` as a file path | Yes, on resolved handler names |
| `-i`, `--index` | Enumeration of protected folders through `::$INDEX_ALLOCATION` | Only with `-i` added, or `--full` |
| `--bypass-probe` | Cookieless bypass of native IIS access controls | No, opt-in only |

The automatic runs are read-only, except the NemesIIS check, which makes the
target compile and run a benign marker payload. Files disclosed by a probe are
saved under `shortscan-loot/`; change the location with `--loot-dir`.

The [usage guide](docs/USAGE.md) has worked examples, limits and false-positive
controls for these options. `shortscan --help` lists every option.

## What's new in 1.96.1

- Dotfiles such as `.env` are now flagged as sensitive, and `.env` is queued for
  the source-disclosure probe.
- WebDAV name-lift: falls back to the href when a server returns a path-like
  `displayname`, and no longer lists already-known names with spaces as new.
- `--desync-probe` frames responses properly, so a status line echoed in a body
  is no longer counted as a separate response.
- Updated Go to 1.26.12 and `golang.org/x/net` to 0.64.0, clearing four
  `govulncheck` advisories. Removed the redundant `pkg/maths` package.

See the [changelog](CHANGELOG.md) for earlier releases.

## Companion tools

| Tool | Purpose |
| --- | --- |
| `shortutil` | Builds checksum tables from wordlists and calculates 8.3 checksums |
| `shortgen` | Turns 8.3 fragments and scraped names into a candidate wordlist |
| `shortloot` | Extracts names, strings and build paths from disclosed .NET assemblies |

```sh
shortutil wordlist names.txt > names.rainbow
shortscan -w names.rainbow https://www.example.org/

shortloot --literals --grep "password,server=" *.dll
```

For the origin of the built-in wordlist, see
[its documentation](pkg/shortscan/resources/README.md).

## Development

```sh
go vet ./...
go test -race ./...
```

The scanner lives in `pkg/shortscan`, with one file per technique. The
[code layout](docs/USAGE.md#code-layout) describes the main files.

## Credits

- **Soroush Dalili:** original IIS short filename
  [research](https://soroush.secproject.com/downloadable/microsoft_iis_tilde_character_vulnerability_feature.pdf).
- **Arseniy Sharoglazov:** ASP.NET source code disclosure
  [research](https://swarm.ptsecurity.com/source-code-disclosure-in-asp-net-apps/).
- **[ke0ge](https://github.com/ke0ge/):** implementation of the `-i` feature.
- **[bitquark](https://github.com/bitquark):** original Shortscan project and
  additional research.

## License

[MIT](LICENSE.md)
