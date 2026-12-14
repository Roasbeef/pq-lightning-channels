//go:build race

package chanfsm

// simDefaultRuns is the number of seeds TestSimulation runs by default under
// the race detector. The simulation runs on one goroutine, so the race
// detector finds nothing in it, and it slows P-521 arithmetic about tenfold;
// a short run keeps make check quick. The full count runs without -race.
const simDefaultRuns = 32
