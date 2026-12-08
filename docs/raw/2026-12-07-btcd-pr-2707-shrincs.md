# btcd pull request 2707, the SHRINCS implementation

Pointer, not a copy.

- Source: btcsuite/btcd pull request 2707, module
  `github.com/btcsuite/btcd/shrincs`, head commit `fb1633bf72b1`.
- How it is used: `pqsig/` imports it. The commit does not resolve through
  the base repository, so `go.mod` replaces the module with the author's
  fork `github.com/Roasbeef/btcd/shrincs` at the same commit
  (pqsig/README.md). The replace is dropped once the pull request merges.
- Read: the package's behaviour was read through its use. `pqsig/README.md`
  records what `Structure.leafSelect` does, the layout of a stateful
  signature, and that the stateful path draws no randomness. No repository
  document records reading the pull request's description or review.
- Not checked: whether the implementation matches the SHRINCS specification
  beyond the tests in `pqsig/`.
