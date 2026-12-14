//go:build race

package chansig

// raceEnabled reports whether the tests run under the race detector, which
// slows P-521 arithmetic about tenfold.
const raceEnabled = true
