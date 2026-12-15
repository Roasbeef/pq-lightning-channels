import PqChain.Flow.Sound
import PqChannels.Ledger.Bounds
import PqChannels.Ledger.Invariants

/-!
  # From the ledger to the commitment transaction

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The turn protocol's state is the ledger of `docs/formal/lean`
  (`PqChannels.Ledger`), a model of the Go package `ledger` that is checked
  against calls recorded from the Go code. This module imports it, with
  nothing copied, and gives the function from a ledger commitment to the
  `Commitment` the transaction builder takes.

  ## What the ledger holds, and what is added

  A ledger commitment is a height and a table: for each party, the entries
  it offered, each with a status (live, fulfilled or failed) and a lock
  kind (hash or point). The height is the commitment number. **The
  ledger model holds no amounts.** The Lean model's `Funding` adds them, an
  amount for each entry and an opening balance for each party, and proves
  `conservation` for that accounting; `PqChannels.Ledger.Bounds` adds
  BOLT 2's bound on what a node offers and proves that with it no balance
  of a reachable state is negative. Since 2026-12-14 the Go ledger has
  amounts and the same bound, tied to `execA` by recorded calls. Neither
  has a payment hash or an expiry.

  So the function takes, beside the ledger commitment:

  * `Terms`: the ledger model's `Funding`, read in millisatoshis, and each
    entry's payment hash and `cltv_expiry`;
  * `Params`: the funding outpoint, keys and amount, each owner's dust
    limit, and the obscuring factor;
  * the `CommitKeys` of the commitment, which hold the per-commitment data.

  `commitmentOf` is the commitment of an owner over a ledger commitment,
  each amount rounded down to whole satoshis as BOLT 3 does (`msatToSat`),
  and `ofLedger` picks the ledger commitment: a node's ledger has its own
  commitment and its peer's, so `ofLedger .. .local l` is the node's
  commitment and `ofLedger .. .remote l` is the peer's.

  ## What is proved

  | Theorem | Statement |
  |---|---|
  | `mem_entries_iff`, `entryOf` | The commitment's entries are exactly the live entries of the table. Each has the ledger model's amount, the ledger's lock kind (a hash lock with its payment hash, or a point lock), its expiry, and is offered exactly when its offerer is the owner. |
  | `outputs_iff` | **The outputs of the commitment transaction are exactly**: `to_local` with the owner's ledger balance and `to_remote` with the other party's, each rounded down to satoshis and present when at or above the owner's dust limit; for each live entry whose rounded amount is at or above the dust limit, that amount to the tree of its lock kind and direction; and the anchor. |
  | `trimmed_entryOf` | **Dust trimming (CT4)**: an entry is trimmed exactly when its amount, rounded down to satoshis, is below the owner's dust limit. |
  | `commitmentNumber_tx` | **The commitment number in the transaction is the ledger's height**: the number read back from the built transaction's sequence and lock time, with the obscuring factor removed, is the height. |
  | `total_commitmentOf` | **Totals are conserved, up to rounding.** A thousand times the balances and the entries of the commitment, in satoshis, and the millisatoshis rounding leaves out (`residue`) add up to the funding amount in millisatoshis. This is the ledger model's `conservation`. |
  | `shortfall_commitmentOf`, `total_exact` | The balances and entries are at most the funding amount, short of it by the residue divided by 1,000, which is less than the number of entries plus two; with no residue they are the funding amount exactly. |
  | `outputs_conserved` | The outputs of the commitment transaction, its fee (a balance below the dust limit and the trimmed amounts beyond the anchor's cap) and the rounding add up to the funding amount. |
  | `solvent_of_reachableA` | **The bound on offers gives `Solvent`**: every commitment of a ledger state reachable with the bound is solvent, when the opening balances are the funding amount. |
  | `closePays_le` | **A cooperative close pays at most the ledger's balances**, rounded down: the closee its own and the closer at most its own, the rest being fee (`ClosePays`). |
  | `admits_commitmentOf` | The commitment is a commitment of the channel, so it passes that guard of the `fund` and `update` steps of `PqChain/Flow/Machine.lean`. |
  | `number_commitmentOf` | The commitment's number, as the channel reads it, is the ledger's height, so heights that advance by one pass the `update` step's guard on numbers. |
  | `mirror_commitmentOf`, `mirror_ofLedger_idle` | The two parties' commitments over one ledger commitment are the two sides of one state (`Mirror`), and so are the two commitments of a ledger that satisfies the ledger model's invariant and is between turns. |

  ## Hypotheses, and what they stand for

  `Solvent` is the hypothesis of the conservation rows and of
  `admits_commitmentOf`: both balances of the table are not negative, and
  the two opening balances add up to the funding amount in millisatoshis.
  The ledger's own rules do not give the first
  (`PqChannels.Ledger.negative_balance_reachable`). The bound on offers of
  `PqChannels.Ledger.Bounds` does: `solvent_of_reachableA` derives
  `Solvent` from `ReachableA`, with the values of the bound (`Limits`)
  left as parameters. The worked run of `PqChain/Flow/Tests.lean`
  evaluates `Solvent` at each of its states.

  `commitmentNumber_tx` takes the height and the obscuring factor below
  `2 ^ 48`, the width of BOLT 3's commitment number.

  ## What is not here

  * **The two nodes' ledgers.** A ledger is one node's state. Nothing here
    says that the peer's ledger holds the same table, which is the turn
    protocol's property P2 between nodes and is model checked, not proved.
  * **Where the rounding goes.** The millisatoshis rounding leaves out
    are in no output, so they go to the miner. Rule CT9 says the anchor
    holds "the trimmed and rounded value", and the rule it cites was not
    read; `PqChain/Tx/Channel.lean` puts only the trimmed amounts in the
    anchor.
  * **The digest.** The ledger signs a digest of the table and the height
    as a stand-in for the transactions (document 2, rule SG1). That the
    digest determines the transactions `commitmentOf` builds is not
    stated: the model's digest has no amounts either, though the Go
    ledger's has carried each entry's amount since 2026-12-14.
  * **A step of the ledger.** `PqChain/Flow/Tests.lean` advances a table
    with the ledger model's own `Table.apply`, the model of the Go
    ledger's `Table.apply`. The ledger's turn phases are not
    tied to the `update` step, which stands for one whole turn.
-/

namespace PqChain.Flow

open BtcLean BtcLean.Serialize BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq
open PqChain.Script PqChain.Tx PqChannels

/-- What a commitment needs about the entries that the ledger does not
hold. -/
structure Terms where
  /-- The ledger model's amounts: each entry's amount and the two opening
  balances, in satoshis. `local` is the node the ledger belongs to. -/
  funding : Ledger.Funding
  /-- The payment hash of an entry locked by a hash. -/
  paymentHash : Ledger.HtlcKey → Hash256
  /-- The `cltv_expiry` of an entry. -/
  expiry : Ledger.HtlcKey → LockValue

/-- What a commitment needs about the channel. -/
structure Params where
  /-- The funding outpoint. -/
  funding : OutPoint
  /-- The keys of the funding tree. -/
  fundingKeys : FundingKeys
  /-- The amount of the funding output. -/
  fundingValue : UInt64
  /-- Each party's `dust_limit_satoshis`. -/
  dustLimit : Ledger.Party → UInt64
  /-- The obscuring factor of the commitment number (CT2). -/
  obscuringFactor : Nat

/-- **Millisatoshis to satoshis** (BOLT 3): the amount of an output is the
millisatoshi amount divided by 1,000 and rounded down. -/
def msatToSat (msat : Nat) : Nat := msat / 1000

/-- The live entries a party offered, by key, in the order of their ids. -/
def liveKeys (t : Ledger.Table) (p : Ledger.Party) : List Ledger.HtlcKey :=
  ((t.col p).zipIdx.filter fun x => x.1 == .live).map fun x => ⟨p, x.2⟩

/-- **The entry of a commitment for a live entry of the table.** It is
offered when its offerer is the commitment's owner. Its lock is the
ledger's lock kind: a hash lock with the entry's payment hash, or a point
lock. Its amount and expiry are the terms'. -/
def entryOf (terms : Terms) (t : Ledger.Table) (owner : Ledger.Party) (key : Ledger.HtlcKey) :
    Entry where
  offered := key.offerer = owner
  lock :=
    match t.lock key with
    | .hash => .hash (terms.paymentHash key)
    | .point => .point
  amount := UInt64.ofNat (msatToSat (terms.funding.amt key))
  expiry := terms.expiry key

/-- **The commitment of an owner over a ledger commitment.** The balances
are the ledger model's for the owner and for the other party, the entries
are the table's live entries, those the ledger's `local` party offered
first whoever the owner is, and the obscured commitment number is the ledger's height XOR the obscuring factor, as in
BOLT 3 (CT2). -/
def commitmentOf (params : Params) (terms : Terms) (keys : CommitKeys) (owner : Ledger.Party)
    (c : Ledger.Commitment) : Commitment where
  keys := keys
  fundingKeys := params.fundingKeys
  funding := params.funding
  fundingValue := params.fundingValue
  toLocal := UInt64.ofNat (msatToSat (terms.funding.balance c.table owner).toNat)
  toRemote := UInt64.ofNat (msatToSat (terms.funding.balance c.table owner.other).toNat)
  dustLimit := params.dustLimit owner
  entries := (liveKeys c.table .local ++ liveKeys c.table .remote).map
    (entryOf terms c.table owner)
  obscured := c.height ^^^ params.obscuringFactor

/-- **A party's commitment, from a node's ledger.** The ledger holds the
node's own commitment and its peer's: `.local` gives the first and
`.remote` the second, each from the side of its owner. -/
def ofLedger (params : Params) (terms : Terms) (keys : CommitKeys) (owner : Ledger.Party)
    (l : Ledger.Ledger) : Commitment :=
  commitmentOf params terms keys owner
    (match owner with
    | .local => l.loc
    | .remote => l.rem)

variable {params : Params} {terms : Terms} {keys : CommitKeys} {owner : Ledger.Party}
  {c : Ledger.Commitment} {rule : Rule}

/-! ## The entries are the table's live entries -/

/-- A key is among a party's live keys exactly when the party offered it
and the table has it live. -/
theorem mem_liveKeys {t : Ledger.Table} {p : Ledger.Party} {key : Ledger.HtlcKey} :
    key ∈ liveKeys t p ↔ key.offerer = p ∧ t.status key = .live := by
  simp only [liveKeys, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨hx, hlive⟩, rfl⟩
    have hget : (t.col p)[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.mp hx
    refine ⟨rfl, ?_⟩
    simp [Ledger.Table.status, Ledger.Col.get, List.getD_eq_getElem?_getD, hget, hlive]
  · rintro ⟨rfl, h⟩
    refine ⟨(.live, key.id), ⟨List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩, rfl⟩
    simp only [Ledger.Table.status, Ledger.Col.get, List.getD_eq_getElem?_getD] at h
    cases hget : (t.col key.offerer)[key.id]? with
    | none => simp [hget] at h
    | some s =>
      simp only [hget, Option.getD_some] at h
      simp [h]

/-- **The entries of the commitment are exactly the live entries of the
table.** An entry that is fulfilled or failed has no entry: its amount is
in a balance. -/
theorem mem_entries_iff {e : Entry} :
    e ∈ (commitmentOf params terms keys owner c).entries ↔
      ∃ key, c.table.status key = .live ∧ e = entryOf terms c.table owner key := by
  simp only [commitmentOf, List.mem_map, List.mem_append, mem_liveKeys]
  constructor
  · rintro ⟨key, (⟨-, h⟩ | ⟨-, h⟩), rfl⟩ <;> exact ⟨key, h, rfl⟩
  · rintro ⟨key, h, rfl⟩
    refine ⟨key, ?_, rfl⟩
    cases hp : key.offerer
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨rfl, h⟩

/-! ## The outputs -/

/-- **The outputs of the commitment transaction, from the ledger** (CT3,
CT4, CT9). An output of the transaction is one of:

1. `to_local`, of the owner's ledger balance, when that is at or above
   the owner's dust limit;
2. `to_remote`, of the other party's ledger balance, on the same
   condition;
3. for a live entry of the table whose amount is at or above the owner's
   dust limit, that amount to the tree of the entry: offered or received
   by its offerer, HTLC or PTLC by the ledger's lock kind, with the
   entry's payment hash and expiry;
4. the anchor.

And each of those is an output. -/
theorem outputs_iff {out : TxOut} :
    out ∈ (commitmentOf params terms keys owner c).outputs rule ↔
      (params.dustLimit owner ≤
          UInt64.ofNat (msatToSat (terms.funding.balance c.table owner).toNat) ∧
        out = txOut rule keys.toLocalOutput
          (UInt64.ofNat (msatToSat (terms.funding.balance c.table owner).toNat))) ∨
      (params.dustLimit owner ≤
          UInt64.ofNat (msatToSat (terms.funding.balance c.table owner.other).toNat) ∧
        out = txOut rule keys.toRemote.output
          (UInt64.ofNat (msatToSat (terms.funding.balance c.table owner.other).toNat))) ∨
      (∃ key, c.table.status key = .live ∧
        ¬ UInt64.ofNat (msatToSat (terms.funding.amt key)) < params.dustLimit owner ∧
        out = txOut rule ((entryOf terms c.table owner key).tree keys)
          (UInt64.ofNat (msatToSat (terms.funding.amt key)))) ∨
      out = anchorOut (commitmentOf params terms keys owner c).anchorValue := by
  rw [Commitment.mem_outputs_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  constructor
  · rintro ⟨e, he, ht, rfl⟩
    obtain ⟨key, hlive, rfl⟩ := mem_entries_iff.mp he
    exact ⟨key, hlive, by simpa [Commitment.trimmed, commitmentOf, entryOf] using ht, rfl⟩
  · rintro ⟨key, hlive, ht, rfl⟩
    exact ⟨_, mem_entries_iff.mpr ⟨key, hlive, rfl⟩,
      by simpa [Commitment.trimmed, commitmentOf, entryOf] using ht, rfl⟩

/-! ## The commitment number -/

/-- The obscured commitment number a commitment transaction carries: the
low 24 bits of its input's sequence, then the low 24 bits of its lock time
(CT2). -/
def obscuredOf (t : Tx) : Option Nat :=
  t.body.inputs.val.head?.map fun input =>
    input.sequence.toNat % 2 ^ 24 * 2 ^ 24 + t.body.lockTime.toNat % 2 ^ 24

/-- A commitment transaction carries its commitment's obscured number,
when that is 48 bits. -/
theorem obscuredOf_tx {c : Commitment} {leaf : Nat} {material : Mat} {t : Tx}
    (h : c.tx rule leaf material = some t) (ho : c.obscured < 2 ^ 48) :
    obscuredOf t = some c.obscured := by
  obtain ⟨-, hlock, hin, -⟩ := Commitment.tx_fields h
  have h1 : 0x20000000 + c.obscured % 2 ^ 24 < 2 ^ 32 := by omega
  have h2 : 0x80000000 + c.obscured / 2 ^ 24 % 2 ^ 24 < 2 ^ 32 := by omega
  simp only [obscuredOf, hin, hlock, List.head?_cons, Option.map_some, Commitment.lockTime,
    Commitment.sequence, UInt32.toNat_ofNat_of_lt' h1, UInt32.toNat_ofNat_of_lt' h2,
    Option.some.injEq]
  omega

/-- **The commitment number in the transaction is the ledger's height.**
The obscured number read back from the built transaction's sequence and
lock time, XOR the obscuring factor, is the height of the ledger
commitment.

Hypotheses: the builder returned a transaction, and the height and the
obscuring factor are below `2 ^ 48`. -/
theorem commitmentNumber_tx {leaf : Nat} {material : Mat} {t : Tx}
    (h : (commitmentOf params terms keys owner c).tx rule leaf material = some t)
    (hh : c.height < 2 ^ 48) (hf : params.obscuringFactor < 2 ^ 48) :
    (obscuredOf t).map (· ^^^ params.obscuringFactor) = some c.height := by
  rw [obscuredOf_tx h (Nat.xor_lt_two_pow hh hf)]
  simp [commitmentOf, Nat.xor_xor_cancel_right]

/-! ## Conservation, with rounding -/

/-- **The amounts the commitment needs of the ledger.** Neither balance of
the table is negative, and the two opening balances, in millisatoshis, add
up to the funding amount. `solvent_of_reachableA` gives the first for every
commitment of a ledger state reachable with the bound on offers. -/
structure Solvent (params : Params) (terms : Terms) (c : Ledger.Commitment) : Prop where
  /-- The node's balance is not negative. -/
  loc : 0 ≤ terms.funding.balance c.table .local
  /-- The peer's balance is not negative. -/
  rem : 0 ≤ terms.funding.balance c.table .remote
  /-- The opening balances are the funding amount, in millisatoshis. -/
  funded : terms.funding.initLocal + terms.funding.initRemote = 1000 * params.fundingValue.toNat

/-- **The bound on offers gives `Solvent`.** In a ledger state reachable
with the bound of `PqChannels.Ledger.Bounds`, the node's commitment, its
record of the peer's and its in-flight commitment are each `Solvent`, when
the opening balances are the funding amount. -/
theorem solvent_of_reachableA {lim : Ledger.Limits} {l : Ledger.Ledger}
    (h : Ledger.ReachableA lim terms.funding l)
    (hf : terms.funding.initLocal + terms.funding.initRemote = 1000 * params.fundingValue.toNat) :
    Solvent params terms l.loc ∧ Solvent params terms l.rem ∧
      ∀ p, l.inFlight = some p → Solvent params terms p.commitment := by
  obtain ⟨h₁, h₂, h₃⟩ := Ledger.nonneg_reachableA h
  exact ⟨⟨h₁ _, h₁ _, hf⟩, ⟨h₂ _, h₂ _, hf⟩, fun p hp => ⟨h₃ p hp _, h₃ p hp _, hf⟩⟩

/-- **What rounding down leaves out**, in millisatoshis: the remainders of
the two balances and of every live entry's amount below a whole satoshi. -/
def residue (terms : Terms) (owner : Ledger.Party) (c : Ledger.Commitment) : Nat :=
  (terms.funding.balance c.table owner).toNat % 1000 +
    (terms.funding.balance c.table owner.other).toNat % 1000 +
    ((liveKeys c.table .local ++ liveKeys c.table .remote).map
      fun key => terms.funding.amt key % 1000).sum

/-- The amounts of a party's live keys add up to what the ledger model
counts as locked in that party's live entries. -/
theorem sum_liveKeys (f : Ledger.Funding) (t : Ledger.Table) (p : Ledger.Party) :
    ((liveKeys t p).map f.amt).sum = f.locked t p := by
  have key : ∀ (col : Ledger.Col) (n : Nat),
      ((((col.zipIdx n).filter fun x => x.1 == .live).map fun x =>
        f.amt ⟨p, x.2⟩)).sum =
        Ledger.sumFrom (fun i => f.amt ⟨p, i⟩) (fun s => s == .live) n col := by
    intro col
    induction col with
    | nil => intro n; simp [Ledger.sumFrom]
    | cons s col ih =>
      intro n
      simp only [List.zipIdx_cons, List.filter_cons, Ledger.sumFrom]
      split <;> simp [*]
  simpa [liveKeys, List.map_map, Function.comp_def, Ledger.Funding.locked] using key (t.col p) 0

/-- A sum of amounts that fits in 64 bits is unchanged when each amount is
stored in 64 bits. -/
theorem sum_ofNat_toNat {α : Type} (l : List α) (g : α → Nat) (h : (l.map g).sum < 2 ^ 64) :
    (l.map fun a => (UInt64.ofNat (g a)).toNat).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [ih (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]

/-- A sum splits into its whole thousands and its remainders. -/
theorem sum_div_mod {α : Type} (l : List α) (g : α → Nat) :
    1000 * (l.map fun a => g a / 1000).sum + (l.map fun a => g a % 1000).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := Nat.div_add_mod (g a) 1000
    rw [Nat.mul_add]
    omega

/-- **Totals are conserved, up to rounding.** A thousand times the two
balances and the entries of the commitment, in satoshis, and the
millisatoshis that rounding down leaves out add up to the funding amount in
millisatoshis. This is the ledger model's `conservation` for the table,
carried to the commitment.

Hypothesis: `Solvent`. -/
theorem total_commitmentOf (hs : Solvent params terms c) :
    1000 * (commitmentOf params terms keys owner c).total + residue terms owner c =
      1000 * params.fundingValue.toNat := by
  have hcons := Ledger.conservation terms.funding c.table
  have hl := hs.loc
  have hr := hs.rem
  have hf := hs.funded
  have hlt : params.fundingValue.toNat < 2 ^ 64 := params.fundingValue.toNat_lt
  have hsz : UInt64.size = 2 ^ 64 := rfl
  have hraw : ((liveKeys c.table .local ++ liveKeys c.table .remote).map
      terms.funding.amt).sum = terms.funding.pending c.table := by
    simp [List.map_append, List.sum_append, sum_liveKeys, Ledger.Funding.pending]
  have hdm := sum_div_mod (liveKeys c.table .local ++ liveKeys c.table .remote) terms.funding.amt
  have hpend : terms.funding.pending c.table ≤ 1000 * params.fundingValue.toNat := by omega
  have hsum : (((liveKeys c.table .local ++ liveKeys c.table .remote).map
      (entryOf terms c.table owner)).map (·.amount.toNat)).sum =
      ((liveKeys c.table .local ++ liveKeys c.table .remote).map
        fun key => terms.funding.amt key / 1000).sum := by
    have hmap : ((liveKeys c.table .local ++ liveKeys c.table .remote).map
        (entryOf terms c.table owner)).map (·.amount.toNat) =
        (liveKeys c.table .local ++ liveKeys c.table .remote).map
          fun key => (UInt64.ofNat (terms.funding.amt key / 1000)).toNat := by
      simp [entryOf, msatToSat, Function.comp_def]
    rw [hmap, sum_ofNat_toNat _ _ (by omega)]
  have hA := Nat.div_add_mod (terms.funding.balance c.table owner).toNat 1000
  have hB := Nat.div_add_mod (terms.funding.balance c.table owner.other).toNat 1000
  have hbal : (terms.funding.balance c.table owner).toNat +
      (terms.funding.balance c.table owner.other).toNat + terms.funding.pending c.table =
      1000 * params.fundingValue.toNat := by
    cases owner <;> simp only [Ledger.Party.other] <;> omega
  have hA' : (terms.funding.balance c.table owner).toNat / 1000 < 2 ^ 64 := by omega
  have hB' : (terms.funding.balance c.table owner.other).toNat / 1000 < 2 ^ 64 := by omega
  simp only [Commitment.total, commitmentOf, hsum, residue, msatToSat,
    UInt64.toNat_ofNat_of_lt' hA', UInt64.toNat_ofNat_of_lt' hB']
  omega

/-- **The rounding is less than a satoshi per amount.** What the
commitment's balances and entries fall short of the funding amount, in
satoshis, is the residue divided by 1,000, which is less than the number of
its entries plus two. -/
theorem shortfall_commitmentOf (hs : Solvent params terms c) :
    (commitmentOf params terms keys owner c).total ≤ params.fundingValue.toNat ∧
      1000 * (params.fundingValue.toNat - (commitmentOf params terms keys owner c).total) =
        residue terms owner c ∧
      params.fundingValue.toNat - (commitmentOf params terms keys owner c).total <
        (commitmentOf params terms keys owner c).entries.length + 2 := by
  have ht := total_commitmentOf (keys := keys) (owner := owner) hs
  have hlen : (commitmentOf params terms keys owner c).entries.length =
      (liveKeys c.table .local ++ liveKeys c.table .remote).length := by
    simp [commitmentOf]
  have hres : residue terms owner c <
      1000 * ((liveKeys c.table .local ++ liveKeys c.table .remote).length + 2) := by
    have hl : ∀ (l : List Ledger.HtlcKey),
        (l.map fun key => terms.funding.amt key % 1000).sum ≤ 999 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := Nat.mod_lt (terms.funding.amt a) (by decide : 1000 > 0)
        omega
    have h1 := Nat.mod_lt (terms.funding.balance c.table owner).toNat (by decide : 1000 > 0)
    have h2 := Nat.mod_lt (terms.funding.balance c.table owner.other).toNat
      (by decide : 1000 > 0)
    have h3 := hl (liveKeys c.table .local ++ liveKeys c.table .remote)
    simp only [residue]
    omega
  rw [hlen]
  refine ⟨by omega, by omega, by omega⟩

/-- **Whole satoshis round to nothing.** When the residue is 0, as it is
when the opening balances and every amount are whole satoshis, the balances
and entries add up to the funding amount exactly. -/
theorem total_exact (hs : Solvent params terms c) (h0 : residue terms owner c = 0) :
    (commitmentOf params terms keys owner c).total = params.fundingValue.toNat := by
  have := total_commitmentOf (keys := keys) (owner := owner) hs
  omega

/-- **The outputs, the fee and the rounding of the commitment transaction
add up to the funding amount.** The fee is `Commitment.fee`: a balance
below the dust limit and the trimmed amounts beyond the anchor's cap. The
rounding is what the balances and entries fall short of the funding amount
(`shortfall_commitmentOf`), which no output holds either.

Hypothesis: `Solvent`. -/
theorem outputs_conserved (hs : Solvent params terms c) :
    outSum ((commitmentOf params terms keys owner c).outputs rule) +
      (commitmentOf params terms keys owner c).fee +
      (params.fundingValue.toNat - (commitmentOf params terms keys owner c).total) =
      params.fundingValue.toNat := by
  have h₁ := Commitment.outSum_outputs rule (commitmentOf params terms keys owner c)
  have h₂ := (shortfall_commitmentOf (keys := keys) (owner := owner) hs).1
  omega

/-- **An entry is trimmed when its amount, rounded down to satoshis, is
below the owner's dust limit** (CT4). -/
theorem trimmed_entryOf (key : Ledger.HtlcKey) :
    (commitmentOf params terms keys owner c).trimmed (entryOf terms c.table owner key) =
      decide (UInt64.ofNat (msatToSat (terms.funding.amt key)) < params.dustLimit owner) := by
  simp [Commitment.trimmed, commitmentOf, entryOf]

/-- **A commitment from the ledger is a commitment of the channel.** It
passes the guard of the `fund` and `update` steps.

Hypotheses: the channel is the one the parameters describe, and
`Solvent`. -/
theorem admits_commitmentOf {ch : Channel} (hf : ch.funding = params.funding)
    (hk : ch.keys = params.fundingKeys) (hv : ch.value = params.fundingValue)
    (hs : Solvent params terms c) : ch.Admits (commitmentOf params terms keys owner c) :=
  have h := shortfall_commitmentOf (keys := keys) (owner := owner) hs
  ⟨hf.symm, hk.symm, hv.symm, by rw [hv]; exact h.1, by rw [hv]; omega⟩

/-! ## The other guards of the machine -/

/-- **The commitment's number is the ledger's height.** A channel with the
parameters' obscuring factor reads the height back. -/
theorem number_commitmentOf {ch : Channel} (hf : ch.factor = params.obscuringFactor) :
    ch.number (commitmentOf params terms keys owner c) = c.height := by
  simp [Channel.number, commitmentOf, hf, Nat.xor_xor_cancel_right]

/-- **The two parties' commitments over one ledger commitment are the two
sides of one state.** Each party's balance in its own commitment is its
balance in the other's, and the entries are the same, each offered in one
and received in the other. The keys may differ. -/
theorem mirror_commitmentOf {keys' : CommitKeys} :
    Mirror (commitmentOf params terms keys .local c) (commitmentOf params terms keys' .remote c) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [commitmentOf, List.map_map]
  apply List.map_congr_left
  intro key _
  simp only [Function.comp_apply, flipEntry, entryOf]
  cases key.offerer <;> simp

/-- The two commitments of a ledger whose own commitment and peer's are
equal are the two sides of one state. -/
theorem mirror_ofLedger {keys' : CommitKeys} {l : Ledger.Ledger} (h : l.rem = l.loc) :
    Mirror (ofLedger params terms keys .local l) (ofLedger params terms keys' .remote l) := by
  simp only [ofLedger, h]
  exact mirror_commitmentOf

/-- **The two commitments of a ledger between turns are the two sides of
one state.** The ledger model's invariant `WF` says a ledger that is idle
holds one commitment twice. Inside a turn the two differ, and the
machine's `update` is a whole turn.

Hypotheses: the ledger satisfies the ledger model's invariant, and it is
idle, holding the turn or waiting for it. -/
theorem mirror_ofLedger_idle {keys' : CommitKeys} {l : Ledger.Ledger} (hw : Ledger.WF l)
    (hidle : l.turn = .holdIdle ∨ ∃ requested, l.turn = .waitIdle requested) :
    Mirror (ofLedger params terms keys .local l) (ofLedger params terms keys' .remote l) := by
  apply mirror_ofLedger
  obtain ⟨-, h⟩ := hw
  rcases hidle with hi | ⟨requested, hi⟩ <;> simpa [hi] using h

/-! ## The closing amounts -/

/-- A split `closeSplit` allows pays at most the two balances. -/
theorem closeSplit_le {closer closee dust : UInt64} {vs : List UInt64}
    (h : Channel.closeSplit closer closee dust vs = true) :
    (vs.map (·.toNat)).sum ≤ closer.toNat + closee.toNat := by
  match vs, h with
  | [], _ => simp
  | [x], h =>
    simp only [Channel.closeSplit, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases h with rfl | ⟨hx, -⟩
    · omega
    · have := UInt64.le_iff_toNat_le.mp hx; omega
  | [x, y], h =>
    simp only [Channel.closeSplit, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases h with ⟨hx, rfl⟩ | ⟨rfl, hx⟩
    · have := UInt64.le_iff_toNat_le.mp hx; omega
    · have := UInt64.le_iff_toNat_le.mp hx; omega
  | _ :: _ :: _ :: _, h => simp [Channel.closeSplit] at h

/-- **A cooperative close pays at most the ledger's balances.** When the
channel's two commitments are the two sides of a ledger commitment, a
closing transaction that passes `ClosePays` pays out at most the two
ledger balances, rounded down to satoshis. That the closee's output is its
balance is the definition of `ClosePays`, not this theorem. With
`shortfall_commitmentOf`, the balances themselves fall short of the
funding amount only by the rounding.

Hypothesis: the channel's commitments are the ledger's. -/
theorem closePays_le {ch : Channel} {keys' : CommitKeys} {outputs : List TxOut}
    (ho : ch.opener = commitmentOf params terms keys .local c)
    (ha : ch.acceptor = commitmentOf params terms keys' .remote c)
    (hp : ch.ClosePays outputs = true) :
    outSum outputs ≤ msatToSat (terms.funding.balance c.table .local).toNat +
      msatToSat (terms.funding.balance c.table .remote).toNat := by
  have hle : outSum outputs ≤ ch.opener.toLocal.toNat + ch.acceptor.toLocal.toNat := by
    simp only [Channel.ClosePays, Bool.or_eq_true] at hp
    have hsum : outSum outputs = ((outputs.map (·.value)).map (·.toNat)).sum := by
      simp [outSum, List.map_map, Function.comp_def]
    rcases hp with h | h
    · rw [hsum]; exact closeSplit_le h
    · rw [hsum]; have := closeSplit_le h; omega
  have hv : ∀ n : Nat, (UInt64.ofNat n).toNat ≤ n := fun n => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_le _ _
  have h₁ := hv (msatToSat (terms.funding.balance c.table .local).toNat)
  have h₂ := hv (msatToSat (terms.funding.balance c.table .remote).toNat)
  rw [ho, ha] at hle
  simp only [commitmentOf, Ledger.Party.other] at hle
  omega

end PqChain.Flow
