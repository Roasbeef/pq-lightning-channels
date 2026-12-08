# BOLTs pull request 867, option_simplified_update

Pointer, not a copy. BOLT text is CC-BY 4.0, and the spec quotes only short
fragments, attributed to the pull request.

- Source: https://github.com/lightning/bolts/pull/867, by Rusty Russell.
  Closed 2026-05-30 with a request to revive it.
- Read: the full diff, with `gh pr diff 867 -R lightning/bolts`, on
  2026-12-07 (docs/log.md, the first entry). Its review thread holds one
  comment, from the author, asking for a revival.
- Also read, for the reconnection rules: BOLT 2's `channel_reestablish`
  counters (`next_commitment_number` and `next_revocation_number`), as
  docs/log.md records. Which revision of BOLT 2 is not recorded, and the
  repository's documents do not say whether the BOLT 2 text was re-read
  later; docs/design.md marks two of its BOLT 2 statements as recalled, not
  re-read.
- Not read: any discussion of the pull request outside its own thread.
- Where it is used: docs/spec/turn-protocol.md section 1 and the open points
  of section 9, and docs/design.md, "The update protocol: turn taking".
