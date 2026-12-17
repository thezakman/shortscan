package shortscan

import (
	"fmt"
	"net/http"
	"net/url"
	"regexp"
	"strings"
	"sync"

	log "github.com/sirupsen/logrus"
)

const directoryWordSegment = `([\p{L}\p{N}_-]+|\.[\p{L}\p{N}_-][\p{L}\p{N}_.-]*)`

var directoryWordPath = regexp.MustCompile(`^` + directoryWordSegment + `(/` + directoryWordSegment + `)*$`)

// Explicit directory lists take precedence over --auto's explicit -w fallback.
func loadDirectoryWords(a arguments) ([]string, error) {
	if a.IsVuln {
		return nil, nil
	}
	paths := a.DirWordlists
	if len(paths) == 0 && a.Auto {
		paths = a.Wordlists
	}
	if len(paths) == 0 {
		return nil, nil
	}
	wc, err := configureWordlists(paths)
	if err != nil {
		return nil, err
	}
	seen := make(map[string]bool)
	var words []string
	for _, source := range wc.sources {
		_, err := readWordlistSource(source, func(record wordlistRecord) {
			raw := strings.Trim(strings.TrimSpace(record.filename+record.extension), "/")
			if !directoryWordPath.MatchString(raw) {
				return
			}
			segments := strings.Split(raw, "/")
			for i, segment := range segments {
				segments[i] = url.PathEscape(segment)
			}
			path := strings.Join(segments, "/") + "/"
			key := strings.ToLower(path)
			if !seen[key] {
				seen[key] = true
				words = append(words, path)
			}
		})
		if err != nil {
			return nil, err
		}
	}
	return words, nil
}

// Canonical slash redirects must resolve to the exact candidate on the same origin.
func directorySlashRedirect(res *http.Response, requested string) bool {
	if res.StatusCode != 301 && res.StatusCode != 302 && res.StatusCode != 307 && res.StatusCode != 308 {
		return false
	}
	base, err := url.Parse(requested)
	if err != nil {
		return false
	}
	location, err := res.Location()
	if err != nil {
		return false
	}
	location = base.ResolveReference(location)
	return location.Scheme == base.Scheme && location.Host == base.Host &&
		location.EscapedPath() == base.EscapedPath()+"/" && location.RawQuery == "" && location.Fragment == ""
}

// Only differential responses against repeated missing-directory controls enter
// the scan queue. Every queued path still undergoes normal 8.3 calibration.
func discoverWordlistDirectories(hc *http.Client, st *httpStats, base string, words []string, timedOut func() bool) []string {
	progress.startWordlist(base, len(words))
	printHuman(fmt.Sprintf("[DIR-WORDLIST] starting %s · %d entries", base, len(words)))
	missing := make(map[int]bool)
	allowSlashRedirect := true
	for i := 0; i < 3; i++ {
		if timedOut() {
			log.WithField("base", base).WithField("untested", len(words)).Warn("Directory wordlist skipped: time budget exhausted before controls completed")
			return nil
		}
		control := base + randAlnum(24)
		res, err := fetchStatus(hc, st, "GET", control+"/")
		if err != nil {
			log.WithField("base", base).WithError(err).Warn("Directory wordlist skipped: control request failed")
			return nil
		}
		if res.StatusCode == 429 || res.StatusCode >= 500 {
			log.WithField("base", base).WithField("status", res.StatusCode).Warn("Directory wordlist skipped: control returned an unavailable status")
			return nil
		}
		missing[res.StatusCode] = true
		bare, err := fetchStatus(hc, st, "GET", control)
		if err != nil || bare.StatusCode == 429 || bare.StatusCode >= 500 || directorySlashRedirect(bare, control) {
			allowSlashRedirect = false
		}
	}
	concurrency := args.Concurrency
	if concurrency < 1 {
		concurrency = 1
	}
	jobs := make(chan int)
	type outcome uint8
	const (
		untested outcome = iota
		inconclusive
		skipped
		matched
	)
	outcomes := make([]outcome, len(words))
	var wg sync.WaitGroup
	for i := 0; i < concurrency; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for index := range jobs {
				if timedOut() {
					continue
				}
				res, err := fetchStatus(hc, st, "GET", base+words[index])
				// Count one dictionary entry even if it needs both slash variants.
				if allowSlashRedirect && !timedOut() && (err != nil || missing[res.StatusCode] || res.StatusCode >= 300) {
					bareURL := strings.TrimSuffix(base+words[index], "/")
					bare, bareErr := fetchStatus(hc, st, "GET", bareURL)
					if bareErr == nil && directorySlashRedirect(bare, bareURL) {
						outcomes[index] = matched
						progress.incWordlistDone()
						continue
					}
					if bareErr != nil {
						err = bareErr
					} else if bare.StatusCode == 429 || bare.StatusCode >= 500 {
						res = bare
					}
				}
				progress.incWordlistDone()
				if err != nil || res.StatusCode == 429 || res.StatusCode >= 500 {
					outcomes[index] = inconclusive
					continue
				}
				outcomes[index] = skipped
				if missing[res.StatusCode] {
					continue
				}
				// Redirects require a separate location-aware oracle. Restrict discovery
				// here to successful or access-controlled paths with a distinct baseline.
				switch res.StatusCode {
				case 200, 204, 401, 403:
					outcomes[index] = matched
				}
			}
		}()
	}
	for index := range words {
		if timedOut() {
			break
		}
		jobs <- index
	}
	close(jobs)
	wg.Wait()
	var found []string
	var failed, pending int
	for index, result := range outcomes {
		switch result {
		case inconclusive:
			failed++
		case untested:
			pending++
		case matched:
			found = append(found, base+words[index])
		}
	}
	printHuman(fmt.Sprintf("[DIR-WORDLIST] %s · %d entries · %d queued · %d inconclusive · %d untested", base, len(words), len(found), failed, pending))
	for _, candidate := range found {
		printHuman(fmt.Sprintf("[DIR-WORDLIST] queued %s", candidate))
	}
	if failed+pending > 0 {
		log.WithFields(log.Fields{"base": base, "total": len(words), "inconclusive": failed, "untested": pending}).Warn("Directory wordlist partially assessed")
	}
	return found
}
