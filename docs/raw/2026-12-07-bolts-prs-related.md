# Five more BOLTs pull requests

Pointers, not copies. One file for five pull requests, because the record
for all five is the same: docs/design.md says each was "summarized from the
diff by a research pass" on 2026-12-07 and not checked a second time.

| Pull request | What it is, as docs/design.md states it |
|---|---|
| [1228](https://github.com/lightning/bolts/pull/1228) | Zero-fee commitments, feature 40 and 41, merged 2026-05-04 |
| [995](https://github.com/lightning/bolts/pull/995) | Simple taproot channels, merged 2026-05-04 |
| [1340](https://github.com/lightning/bolts/pull/1340) | Upgrade the channel type when splicing, open |
| [1324](https://github.com/lightning/bolts/pull/1324) | TLVs for splicing taproot channels, open |
| [1371](https://github.com/lightning/bolts/pull/1371) | Gossip version 2, open; its `merkle_root_hash` is the model for the announcement proof |

Not read: the diffs themselves, by any agent whose work the repository
records. Where the design draft depends on them: "Moving existing channels"
(1340, 1324) and the funding output (1371). Two statements about BOLT 2
splicing in docs/design.md are marked there as recalled and not re-read.
