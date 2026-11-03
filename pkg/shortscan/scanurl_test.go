package shortscan

import "testing"

func TestNormalizeScanBaseURL(t *testing.T) {
	tests := []struct {
		name string
		in   string
		want string
	}{
		{name: "default https", in: "example.test/app", want: "https://example.test/app/"},
		{name: "preserve escaped path", in: "http://example.test/App%20Data", want: "http://example.test/App%20Data/"},
		{name: "already directory", in: "HTTPS://example.test/", want: "https://example.test/"},
		{name: "trim whitespace", in: "  http://example.test/a  ", want: "http://example.test/a/"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := normalizeScanBaseURL(tt.in)
			if err != nil {
				t.Fatalf("normalizeScanBaseURL(%q): %v", tt.in, err)
			}
			if got != tt.want {
				t.Fatalf("normalizeScanBaseURL(%q) = %q, want %q", tt.in, got, tt.want)
			}
		})
	}
}

func TestNormalizeScanBaseURLRejectsAmbiguousTargets(t *testing.T) {
	for _, raw := range []string{
		"",
		"ftp://example.test/path",
		"https:///missing-host",
		"https://example.test/app?tenant=a",
		"https://example.test/app#section",
	} {
		t.Run(raw, func(t *testing.T) {
			if got, err := normalizeScanBaseURL(raw); err == nil {
				t.Fatalf("normalizeScanBaseURL(%q) = %q, want error", raw, got)
			}
		})
	}
}
