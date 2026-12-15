import PqChannels.Leaf.Counter
import PqChannels.Leaf.Record
import PqChannels.Ledger.Model
import PqChannels.Ledger.Table
import PqChannels.Ledger.Trans
import PqChannels.Ledger.Invariants
import PqChannels.Ledger.Properties
import PqChannels.Ledger.Amounts
import PqChannels.Ledger.Bounds
import PqChannels.Vectors.Check
import PqChannels.Axioms

/-!
# pq-lightning-channels in Lean

Two models of the rule that a one-time leaf never signs two digests
(`Leaf`), a hand-written model of the Go package `ledger` with its invariants
(`Ledger`), the check of that model against calls recorded from the Go code
(`Vectors`), and the axiom audit. See README.md.
-/
