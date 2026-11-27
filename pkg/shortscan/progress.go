package shortscan

import (
	"fmt"
	"os"
	"strings"
	"sync"
	"time"

	"github.com/fatih/color"
)

// progressBar renders a single self-updating status line on stderr so a long,
// output-quiet phase (the recursive enumeration, the recovery cascade) visibly
// shows it is alive: a spinner, the current phase, the BFS queue position, the
// directory being scanned, the live request count/rate from httpStats, and how
// many short names have been found. It is stderr-only and auto-disabled when
// output is redirected, piped, --quiet, or not human, so scripted/redirected
// runs stay byte-for-byte identical. No new dependency: the TTY gate reuses
// fatih/color's own detection (color.NoColor).
type progressBar struct {
	mu            sync.Mutex
	phase         string
	dir           string
	done          int // BFS queue positions processed
	total         int // queue positions known so far (grows as dirs are discovered)
	found         int // confirmed short names
	wordlistDone  int // completed directory candidates, including failed requests
	wordlistTotal int // filtered and deduplicated directory candidates
	st            *httpStats
	on            bool
	// Multi-host parallel mode (--parallel > 1 over several URLs): per-directory
	// phase/dir/queue churn from the concurrent Scans would flicker chaotically
	// between hosts every tick, so it is suppressed and the bar shows aggregate
	// host completion instead. reqs/rate/found stay aggregate either way.
	parallel   bool
	hostsDone  int
	hostsTotal int
	stopCh     chan struct{}
}

var progress = &progressBar{}

// progressActive reports whether a live status line should be drawn. color.NoColor
// is false only when stdout is a colour-capable TTY, the same condition under
// which a self-updating stderr line is wanted.
func progressActive() bool {
	return args.Output == "human" && !args.Quiet && outputWriter == os.Stdout && !color.NoColor
}

// start begins the status line (inert no-op stop when inactive); use
// `defer progress.start(st)()`.
func (p *progressBar) start(st *httpStats) func() {
	if !progressActive() {
		return func() {}
	}
	p.mu.Lock()
	p.st = st
	p.on = true
	p.phase = "scanning"
	p.stopCh = make(chan struct{})
	fmt.Fprint(os.Stderr, "\033[?25l") // hide the cursor so its block does not sit on the gap line
	p.mu.Unlock()
	go p.loop(time.Now())
	return p.stop
}

func (p *progressBar) stop() {
	p.mu.Lock()
	defer p.mu.Unlock()
	if !p.on {
		return
	}
	p.on = false
	close(p.stopCh)
	fmt.Fprint(os.Stderr, "\033[J\033[?25h") // erase the footer and restore the cursor
}

// setParallel switches the bar into multi-host mode. Called once from Run before
// the concurrent Scans launch, so the per-directory setters below become no-ops.
func (p *progressBar) setParallel(totalHosts int) {
	p.mu.Lock()
	p.parallel = true
	p.hostsTotal = totalHosts
	p.phase = "scanning"
	p.mu.Unlock()
}

func (p *progressBar) incHostDone() { p.mu.Lock(); p.hostsDone++; p.mu.Unlock() }

func (p *progressBar) setPhase(phase string) {
	p.mu.Lock()
	if !p.parallel {
		p.phase = phase
	}
	p.mu.Unlock()
}
func (p *progressBar) setDir(dir string) {
	p.mu.Lock()
	if !p.parallel {
		p.dir = dir
	}
	p.mu.Unlock()
}
func (p *progressBar) setQueue(done, total int) {
	p.mu.Lock()
	if !p.parallel {
		p.done, p.total = done, total
	}
	p.mu.Unlock()
}
func (p *progressBar) startWordlist(dir string, total int) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if !p.parallel {
		p.phase, p.dir = "dir-wordlist", dir
		p.wordlistDone, p.wordlistTotal = 0, total
	}
}

func (p *progressBar) incWordlistDone() {
	p.mu.Lock()
	if !p.parallel {
		p.wordlistDone++
	}
	p.mu.Unlock()
}

func (p *progressBar) incFound() { p.mu.Lock(); p.found++; p.mu.Unlock() }

// write runs a stdout emit (a printHuman line) serialised against the footer:
// it erases the footer from its parked top, emits the line (whose trailing
// newline lands the cursor at the new footer top), and the next tick redraws
// the footer below. Holding the mutex across the emit keeps the redraw goroutine
// from interleaving cursor moves with the output. No-op decoration when inactive.
func (p *progressBar) write(emit func()) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.on {
		fmt.Fprint(os.Stderr, "\033[J")
	}
	emit()
}

func (p *progressBar) loop(started time.Time) {
	spin := []rune("⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏")
	ticker := time.NewTicker(120 * time.Millisecond)
	defer ticker.Stop()
	i := 0
	samples := []rateSample{{at: started}}
	for {
		select {
		case <-p.stopCh:
			return
		case <-ticker.C:
			p.mu.Lock()
			on, st := p.on, p.st
			phase, dir := p.phase, p.dir
			done, total, found := p.done, p.total, p.found
			if phase == "dir-wordlist" {
				done, total = p.wordlistDone, p.wordlistTotal
			}
			parallel, hostsDone, hostsTotal := p.parallel, p.hostsDone, p.hostsTotal
			p.mu.Unlock()
			if !on {
				return
			}
			reqs := 0
			if st != nil {
				st.Lock()
				reqs = st.attemptsStarted
				st.Unlock()
			}
			var rate float64
			var haveRate bool
			samples, rate, haveRate = recentRequestRate(samples, rateSample{time.Now(), reqs})

			var b strings.Builder
			fmt.Fprintf(&b, "%c %s", spin[i%len(spin)], phase)
			if parallel {
				// Aggregate host completion instead of the per-directory churn.
				fmt.Fprintf(&b, " [%d/%d hosts]", hostsDone, hostsTotal)
			} else {
				if total > 0 {
					fmt.Fprintf(&b, " [%d/%d]", done, total)
				}
			}
			prefix := b.String()
			b.Reset()
			b.WriteString(" · (")
			if found > 0 {
				fmt.Fprintf(&b, "%d found - ", found)
			}
			if phase != "dir-wordlist" {
				fmt.Fprintf(&b, "%d reqs ", reqs)
			}
			if haveRate {
				fmt.Fprintf(&b, "%.1f req/s)", rate)
			} else {
				b.WriteString("… req/s)")
			}
			if parallel {
				dir = ""
			}
			line := footerLine(prefix, dir, b.String(), terminalColumns())
			i++
			p.mu.Lock()
			if p.on {
				// 2-line footer: erase from the parked top, leave a blank gap line,
				// write the status on the next line, then park back on the (blank)
				// gap line so a stdout write pushes the whole footer down together.
				fmt.Fprintf(os.Stderr, "\033[J\n%s\033[1A\r", line)
			}
			p.mu.Unlock()
		}
	}
}

type rateSample struct {
	at       time.Time
	requests int
}

// Retain the nearest sample at or before the one-second cutoff.
func recentRequestRate(history []rateSample, current rateSample) ([]rateSample, float64, bool) {
	first := 0
	for first+1 < len(history) && current.at.Sub(history[first+1].at) >= time.Second {
		first++
	}
	if first > 0 {
		history = history[:copy(history, history[first:])]
	}
	history = append(history, current)
	elapsed := current.at.Sub(history[0].at)
	if elapsed < time.Second {
		return history, 0, false
	}
	return history, float64(current.requests-history[0].requests) / elapsed.Seconds(), true
}

func terminalColumns() int {
	w := 120
	if c := os.Getenv("COLUMNS"); c != "" {
		fmt.Sscanf(c, "%d", &w)
	}
	return max(10, w)
}

func footerLine(prefix, dir, metrics string, width int) string {
	room := width - 1 - len([]rune(prefix)) - len([]rune(metrics)) - 1
	if dir != "" && room > 0 {
		path := []rune(dir)
		if len(path) > room {
			dir = string(path[:room-1]) + "…"
		}
		prefix += " " + dir
	}
	line := []rune(prefix + metrics)
	return string(line[:min(len(line), width-1)])
}
