package shortscan

import (
	"bytes"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	log "github.com/sirupsen/logrus"
)

func TestDirectoryWordlistSelection(t *testing.T) {
	dir := t.TempDir()
	a := filepath.Join(dir, "names")
	b := filepath.Join(dir, "dirs")
	if err := os.WriteFile(a, []byte("logs\nLOGS\ncommon/scripts/\n.git\n.well-known/acme-challenge\n.env\napp.js\nx&y\nfoo?id=1\n../escape\nhttps://other/\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(b, []byte("assets\nApp_Data/v2-beta/\nindex.aspx\n.well-known\n.git\n.env.local\ncache/.svn/entries\n.\n..\n.git/../escape\n.git/./objects\nrelease.1/static\nx&y\na?b\nfoo=bar\n"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		a    arguments
		want []string
	}{
		{arguments{Wordlists: []string{a}}, nil},
		{arguments{Auto: true, Wordlists: []string{a}}, []string{"logs/", "common/scripts/", ".git/", ".well-known/acme-challenge/", ".env/"}},
		{arguments{Auto: true, Wordlists: []string{a}, DirWordlists: []string{b}}, []string{"assets/", "App_Data/v2-beta/", ".well-known/", ".git/", ".env.local/", "cache/.svn/entries/"}},
		{arguments{Auto: true}, nil},
		{arguments{IsVuln: true, DirWordlists: []string{filepath.Join(dir, "missing")}}, nil},
	} {
		got, err := loadDirectoryWords(tc.a)
		if err != nil || !reflect.DeepEqual(got, tc.want) {
			t.Fatalf("got %v, %v; want %v", got, err, tc.want)
		}
	}
}

func TestDirectoryDiscoveryRejectsCatchAll(t *testing.T) {
	previousProgress := progress
	progress = &progressBar{done: 7, total: 9}
	defer func() { progress = previousProgress }()

	old := args
	defer func() { args = old }()
	args.Concurrency = 2
	for _, catchAll := range []bool{false, true} {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if catchAll || r.URL.Path == "/logs/" {
				w.WriteHeader(200)
				return
			}
			w.WriteHeader(404)
		}))
		got := discoverWordlistDirectories(server.Client(), &httpStats{}, server.URL+"/", []string{"logs/", "missing/"}, func() bool { return false })
		server.Close()
		progress.mu.Lock()
		done, total := progress.wordlistDone, progress.wordlistTotal
		queueDone, queueTotal := progress.done, progress.total
		progress.mu.Unlock()
		if done != 2 || total != 2 || queueDone != 7 || queueTotal != 9 {
			t.Fatalf("wordlist progress %d/%d, queue %d/%d", done, total, queueDone, queueTotal)
		}
		want := []string{server.URL + "/logs/"}
		if catchAll {
			want = nil
		}
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("catchAll=%v got %v want %v", catchAll, got, want)
		}
	}
}

func TestDirectoryPartialCoverageWarning(t *testing.T) {
	var output bytes.Buffer
	previous := log.StandardLogger().Out
	log.SetOutput(&output)
	defer log.SetOutput(previous)
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/busy/" {
			w.WriteHeader(http.StatusTooManyRequests)
			return
		}
		w.WriteHeader(http.StatusNotFound)
	}))
	defer server.Close()
	discoverWordlistDirectories(server.Client(), &httpStats{}, server.URL+"/", []string{"busy/", "absent/"}, func() bool { return false })
	for _, field := range []string{"inconclusive=1", "untested=0", "total=2"} {
		if !strings.Contains(output.String(), field) {
			t.Fatalf("missing %q in %s", field, output.String())
		}
	}
}

// A directory can return the same 403 as missing slash paths and still disclose
// its existence through /logs -> /logs/. Generic slash redirects must be rejected.
func TestDirectoryCanonicalRedirectRecovery(t *testing.T) {
	old := args
	defer func() { args = old }()
	args.Concurrency = 2
	for _, generic := range []bool{false, true} {
		server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if !strings.HasSuffix(r.URL.Path, "/") && (generic || r.URL.Path == "/logs") {
				http.Redirect(w, r, r.URL.Path+"/", http.StatusMovedPermanently)
				return
			}
			w.WriteHeader(http.StatusForbidden)
		}))
		client := server.Client()
		client.CheckRedirect = func(_ *http.Request, _ []*http.Request) error { return http.ErrUseLastResponse }
		got := discoverWordlistDirectories(client, &httpStats{}, server.URL+"/", []string{"logs/", "absent/"}, func() bool { return false })
		server.Close()
		var want []string
		if !generic {
			want = []string{server.URL + "/logs/"}
		}
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("generic=%v got %v want %v", generic, got, want)
		}
	}
}
