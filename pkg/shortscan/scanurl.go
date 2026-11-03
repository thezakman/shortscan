package shortscan

import (
	"fmt"
	nurl "net/url"
	"strings"
)

// normalizeScanBaseURL turns a main scan target into an unambiguous directory
// URL before it is deduplicated or used to construct probes. Query strings and
// fragments are rejected: appending probe names to raw input such as
// /app?tenant=x previously changed the query to tenant=x/.aspx while scanning
// /app, which is a different request from the one the operator intended.
func normalizeScanBaseURL(raw string) (string, error) {
	value := strings.TrimSpace(raw)
	if value == "" {
		return "", fmt.Errorf("URL is empty")
	}
	if !strings.Contains(value, "://") {
		value = "https://" + value
	}
	u, err := nurl.Parse(value)
	if err != nil {
		return "", err
	}
	if !strings.EqualFold(u.Scheme, "http") && !strings.EqualFold(u.Scheme, "https") {
		return "", fmt.Errorf("unsupported URL scheme %q (use http or https)", u.Scheme)
	}
	if u.Host == "" {
		return "", fmt.Errorf("URL has no host")
	}
	if u.RawQuery != "" || u.Fragment != "" {
		return "", fmt.Errorf("scan targets must be directory URLs without a query or fragment")
	}
	u.Scheme = strings.ToLower(u.Scheme)
	if !strings.HasSuffix(u.Path, "/") {
		u.Path += "/"
	}
	if u.RawPath != "" && !strings.HasSuffix(u.RawPath, "/") {
		u.RawPath += "/"
	}
	return u.String(), nil
}
