package shortscan

import (
	"errors"
	"net/http"
	"testing"
	"time"
)

func TestLiveAttemptsIncludeInflightAndRetry(t *testing.T) {
	old := args
	defer func() { args = old }()
	args.Retries, args.RetryDelay = 1, 1
	st := &httpStats{}
	calls := 0
	client := &http.Client{Transport: roundTripFunc(func(r *http.Request) (*http.Response, error) {
		calls++
		if st.attemptsStarted != calls || st.requests != 0 {
			t.Fatalf("during attempt %d: started=%d completed=%d", calls, st.attemptsStarted, st.requests)
		}
		return nil, errors.New("test transport failure")
	})}
	_, err := fetchStatus(client, st, "GET", "http://example.invalid/")
	if err == nil || calls != 2 || st.requests != 1 || st.retries != 1 {
		t.Fatalf("calls=%d completed=%d retries=%d err=%v", calls, st.requests, st.retries, err)
	}
}

func TestFooterKeepsMetricsAfterURL(t *testing.T) {
	prefix, url, metrics := "dir-wordlist [2/5]", "https://example.test/long/path", " · (5 reqs 2/s)"
	if got := footerLine(prefix, url, metrics, 120); got != prefix+" "+url+metrics {
		t.Fatal(got)
	}
	width := len([]rune(prefix+metrics)) + 7
	if got := footerLine(prefix, url, metrics, width); got != prefix+" http…"+metrics {
		t.Fatal(got)
	}
}

func TestRecentRequestRate(t *testing.T) {
	base := time.Unix(0, 0)
	var history []rateSample
	for _, tc := range []struct {
		sec, requests int
		want          float64
		ready         bool
	}{
		{0, 459, 0, false}, {1, 479, 20, true}, {3, 519, 20, true}, {4, 569, 50, true}, {5, 569, 0, true},
	} {
		var rate float64
		var ready bool
		history, rate, ready = recentRequestRate(history, rateSample{base.Add(time.Duration(tc.sec) * time.Second), tc.requests})
		if rate != tc.want || ready != tc.ready {
			t.Fatalf("at %ds: got %v, %v", tc.sec, rate, ready)
		}
	}
}
