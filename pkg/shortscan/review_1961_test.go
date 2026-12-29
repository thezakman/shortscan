package shortscan

import (
	"reflect"
	"testing"
)

func TestParseHTTP11StatusLinesFramesResponses(t *testing.T) {
	const second = "HTTP/1.1 302 Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
	for name, tc := range map[string]struct {
		raw  string
		want []string
	}{
		"second response directly after body": {"HTTP/1.1 404 Not Found\r\nContent-Length: 4\r\n\r\nbody" + second, []string{"404 Not Found", "302 Found"}},
		"status line echoed in body":          {"HTTP/1.1 404 Not Found\r\nContent-Length: 19\r\n\r\n\r\nHTTP/1.1 200 OK\r\n" + second, []string{"404 Not Found", "302 Found"}},
		"chunked body":                        {"HTTP/1.1 404 Not Found\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nbody\r\n0\r\n\r\n" + second, []string{"404 Not Found", "302 Found"}},
		"interim response":                    {"HTTP/1.1 100 Continue\r\n\r\n" + second, []string{"100 Continue", "302 Found"}},
		"truncated body":                      {"HTTP/1.1 200 OK\r\nContent-Length: 99\r\n\r\nshort", []string{"200 OK"}},
		"no response":                         {"", nil},
	} {
		t.Run(name, func(t *testing.T) {
			if got := parseHTTP11StatusLines(tc.raw); !reflect.DeepEqual(got, tc.want) {
				t.Fatalf("got %q, want %q", got, tc.want)
			}
		})
	}
}

func TestSensitiveDotfiles(t *testing.T) {
	for _, name := range []string{".env", ".pem", ".config"} {
		if sensitiveFileReason(name) == "" {
			t.Errorf("%s not flagged as sensitive", name)
		}
	}
	if sensitiveFileReason(".gitignore") != "" {
		t.Error(".gitignore should not be flagged")
	}
	if _, ok := sensitiveDisclosureLabel(".env"); !ok {
		t.Error(".env not queued for source disclosure")
	}
}

func TestChildNameRejectsPathLikeDisplayname(t *testing.T) {
	for display, want := range map[string]string{
		"/site/secret.config": "secret.config",
		"..":                  "secret.config",
		"":                    "secret.config",
		"plain name.txt":      "plain name.txt",
	} {
		r := davResponse{Propstats: []davPropstat{{Prop: davProp{Displayname: display}}}}
		if got := childName(r, "/site/secret.config"); got != want {
			t.Errorf("displayname %q: got %q, want %q", display, got, want)
		}
	}
}
