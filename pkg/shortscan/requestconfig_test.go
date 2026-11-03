package shortscan

import (
	"strings"
	"testing"
)

func TestValidateRequestConfigRejectsMalformedValues(t *testing.T) {
	tests := []struct {
		name    string
		headers []string
		cookies []string
	}{
		{name: "header without separator", headers: []string{"Authorization"}},
		{name: "invalid header name", headers: []string{"Bad Header: value"}},
		{name: "header injection", headers: []string{"X-Test: ok\r\nInjected: yes"}},
		{name: "empty host", headers: []string{"Host: "}},
		{name: "cookie without separator", cookies: []string{"session"}},
		{name: "empty cookie name", cookies: []string{"=value"}},
		{name: "invalid cookie name", cookies: []string{"bad name=value"}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if err := validateRequestConfig(tt.headers, tt.cookies); err == nil {
				t.Fatal("expected validation error")
			}
		})
	}
}

func TestNewHTTPRequestKeepsConfiguredHeaderCookieAndHost(t *testing.T) {
	previousArgs := args
	defer func() { args = previousArgs }()
	args.Headers = []string{"X-Test: one:two", "Host: virtual.example.test"}
	args.Cookies = []string{"session=a=b"}

	req, err := newHTTPRequest("GET", "https://origin.example.test/", nil)
	if err != nil {
		t.Fatal(err)
	}
	if got := req.Header.Get("X-Test"); got != "one:two" {
		t.Fatalf("X-Test = %q", got)
	}
	if req.Host != "virtual.example.test" {
		t.Fatalf("Host = %q", req.Host)
	}
	if got := req.Header.Get("Cookie"); !strings.Contains(got, "session=a=b") {
		t.Fatalf("Cookie = %q", got)
	}
}
