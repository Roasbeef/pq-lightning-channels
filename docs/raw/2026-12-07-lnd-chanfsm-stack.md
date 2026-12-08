# The lnd chanfsm stack, the template for the state machine and its checks

Pointers, not copies.

- Sources: lnd pull requests
  [11269](https://github.com/lightningnetwork/lnd/pull/11269) to
  [11274](https://github.com/lightningnetwork/lnd/pull/11274), and the
  protofsm API in pull request
  [11229](https://github.com/lightningnetwork/lnd/pull/11229), which the
  state machine here builds on.
- Read: the pull request descriptions and the package README, directly
  (docs/design.md). docs/log.md records reading the `chanfsm` ledger on the
  local lnd branch `chanfsm-ledger` (`ledger.go`, `restore.go`,
  `reestablish.go`, `ledger_test.go`) and the package README on
  `chanfsm-actor`. Which other lnd branches were read, and which files, is not
  recorded in the repository.
- Pinned: `go.mod` requires lnd at commit
  `8bbd1ddbfbb0340038b00887452872ff07388360`, the head of pull request
  11229, and imports `protofsm` from it (chanfsm/README.md). Pull request
  11229 was still open when the design draft was written.
- Used for structure and technique only. The protocol is different (turn
  taking, no `update_fee`, `turn_unfinished`), so the rules come from this
  repository's spec and never from lnd.
