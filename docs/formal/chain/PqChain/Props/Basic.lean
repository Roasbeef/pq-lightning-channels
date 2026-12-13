import PqChain.Script.Outputs

/-!
  # The vocabulary of the channel's on-chain properties

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  The modules of `PqChain.Script` say, one output at a time, which witnesses
  the base-layer rule accepts. The modules of `PqChain.Props` collect those
  theorems into statements about the channel: which keys' signatures every
  accepted spend of an output carries, which spends wait for a lock, and
  what a spend puts on chain for the other node to read.

  Every statement has the same form: *if the rule accepts this witness,
  then the witness contains such and such*. None says who can produce a
  witness. To read "an accepted spend carries an item that verifies under
  key `K`" as "only the holder of `K` can spend", a reader has to add, from
  outside this package:

  * that the signature scheme of `K` is unforgeable, at the messages the
    statement concerns;
  * that the holder of `K` signed no other message than the ones the
    protocol has it sign;
  * and, for a 32-byte preimage, that SHA-256 is preimage resistant at the
    hash in the script.

  None of these is assumed, stated as an axiom or proved here. The spend
  theorems themselves take one cryptographic hypothesis, `Output.Binding`:
  no tagged-hash input of the tree at hand has a second preimage.

  This module holds the shared definitions.

  * `Accepts`: the base-layer rule accepts a witness for an output's root.
  * `VerifiesP521`, `VerifiesShrincs`: a witness item, read as a signature
    item of a spend through a leaf, verifies under a key with the rule's
    verification parameter. `signed_p521_iff` and `signed_shrincs_iff` say
    that this is exactly what the leaf's `OP_CHECKSIG` asks.
  * `SignedThrough`, `Carries`: the witness is a spend through a leaf and
    one of its items is accepted under a key.
  * `SequenceMet`, `LockTimeMet`: the two lock-time checks written out on
    the spending transaction, with `checkSequence_iff` and
    `checkLockTime_iff`.
-/

namespace PqChain.Props

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript LeanScript.Pq PqChain.Script

/-- The base-layer rule accepts the witness for the output's root. -/
abbrev Accepts (rule : Rule) (flags : Flags) (ctx : SpendContext) (wit : List (List UInt8))
    (d : Output) : Prop :=
  verifyOutput rule flags ctx wit (d.root rule) = .ok ()

/-! ## What a signature check asks -/

/-- The message a signature item of a hash type signs in a spend through a
leaf: BIP341's signature hash of the spending transaction for the input
under verification, with the leaf's `TapLeaf` hash and no executed
`OP_CODESEPARATOR`. It is `none` where BIP341 defines no message. -/
abbrev leafMessage (rule : Rule) (ctx : SpendContext) (l : Leaf) (hashType : UInt8) :
    Option Hash256 :=
  sigMessage ctx (tapleafHash (rule.leafVersion l.kind) l.script) hashType 0xFFFFFFFF

/-- A witness item is a P-521 signature item whose body the rule's P-521
verification accepts under the key, on the message of the spend through the
leaf for the item's hash type. -/
def VerifiesP521 (rule : Rule) (ctx : SpendContext) (l : Leaf) (item key : List UInt8) : Prop :=
  ∃ hashType body m, sigItem .p521 item = some (hashType, body) ∧
    leafMessage rule ctx l hashType = some m ∧
    rule.schemes.verifyP521 key m.bytes body = true

/-- A witness item is a SHRINCS signature item whose body the rule's SHRINCS
verification accepts under the key, on the message of the spend through the
leaf for the item's hash type. -/
def VerifiesShrincs (rule : Rule) (ctx : SpendContext) (l : Leaf) (item key : List UInt8) :
    Prop :=
  ∃ hashType body m, sigItem .shrincs item = some (hashType, body) ∧
    leafMessage rule ctx l hashType = some m ∧
    rule.schemes.verifyShrincs key m.bytes body = true

/-- A P-521 signature item is not empty. -/
theorem ne_nil_of_sigItem_p521 {item : List UInt8} {r : UInt8 × List UInt8}
    (h : sigItem .p521 item = some r) : item ≠ [] := by
  rintro rfl
  simp [sigItem] at h

/-- A SHRINCS signature item is not empty. -/
theorem ne_nil_of_sigItem_shrincs {item : List UInt8} {r : UInt8 × List UInt8}
    (h : sigItem .shrincs item = some r) : item ≠ [] := by
  rintro rfl
  simp [sigItem] at h

/-- **What a check of a P-521 key asks.** In a spend through a leaf of
either kind, an item is accepted under a 66-byte key exactly when it is a
P-521 signature item that verifies under the key on the spend's message. -/
theorem signed_p521_iff {rule : Rule} {ctx : SpendContext} {l : Leaf} {item key : List UInt8}
    (hkey : key.length = 66) :
    Signed (Output.leafEnv rule ctx l) item key ↔ VerifiesP521 rule ctx l item key := by
  have hscheme : keyScheme? l.kind key = some .p521 := (keyScheme?_eq_some_p521 _ _).mpr hkey
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨scheme, hashType, body, m, hs, hi, hm, hv⟩ :=
      (Output.leafEnv_sigOk_iff rule ctx l item key).mp h
    rw [hscheme] at hs
    cases hs
    exact ⟨hashType, body, m, hi, hm, hv⟩
  · rintro ⟨hashType, body, m, hi, hm, hv⟩
    exact ⟨ne_nil_of_sigItem_p521 hi,
      (Output.leafEnv_sigOk_iff rule ctx l item key).mpr ⟨.p521, hashType, body, m, hscheme, hi,
        hm, hv⟩⟩

/-- **What a check of a SHRINCS key asks.** In a spend through a leaf, an
item is accepted under a 48-byte key exactly when the leaf is a PQC leaf and
the item is a SHRINCS signature item that verifies under the key on the
spend's message. -/
theorem signed_shrincs_iff {rule : Rule} {ctx : SpendContext} {l : Leaf}
    {item key : List UInt8} (hkey : key.length = 48) :
    Signed (Output.leafEnv rule ctx l) item key ↔
      l.kind = .pqc ∧ VerifiesShrincs rule ctx l item key := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨scheme, hashType, body, m, hs, hi, hm, hv⟩ :=
      (Output.leafEnv_sigOk_iff rule ctx l item key).mp h
    have h66 : key.length ≠ 66 := by omega
    cases scheme with
    | p521 => exact absurd ((keyScheme?_eq_some_p521 _ _).mp hs) h66
    | shrincs => exact ⟨((keyScheme?_eq_some_shrincs _ _).mp hs).2, hashType, body, m, hi, hm, hv⟩
  · rintro ⟨hkind, hashType, body, m, hi, hm, hv⟩
    exact ⟨ne_nil_of_sigItem_shrincs hi,
      (Output.leafEnv_sigOk_iff rule ctx l item key).mpr ⟨.shrincs, hashType, body, m,
        (keyScheme?_eq_some_shrincs _ _).mpr ⟨hkey, hkind⟩, hi, hm, hv⟩⟩

/-! ## A spend that carries a signature -/

/-- The witness is a spend of the output through the leaf, and one of the
leaf's witness items is accepted under the key in that spend. -/
def SignedThrough (rule : Rule) (ctx : SpendContext) (d : Output) (wit : List (List UInt8))
    (l : Leaf) (key : List UInt8) : Prop :=
  ∃ items, Via rule d wit l items ∧ ∃ item ∈ items, Signed (Output.leafEnv rule ctx l) item key

/-- The witness is a spend of the output through some leaf, one of whose
witness items is accepted under the key in that spend. -/
def Carries (rule : Rule) (ctx : SpendContext) (d : Output) (wit : List (List UInt8))
    (key : List UInt8) : Prop :=
  ∃ l, SignedThrough rule ctx d wit l key

variable {rule : Rule} {ctx : SpendContext} {d : Output} {wit : List (List UInt8)} {l : Leaf}
  {key : List UInt8}

/-- A spend through a leaf with an item accepted under a key. -/
theorem SignedThrough.intro {items : List (List UInt8)} {item : List UInt8}
    (hvia : Via rule d wit l items) (hmem : item ∈ items)
    (hsig : Signed (Output.leafEnv rule ctx l) item key) : SignedThrough rule ctx d wit l key :=
  ⟨items, hvia, item, hmem, hsig⟩

/-- A spend that carries a signature through a named leaf carries it. -/
theorem SignedThrough.carries (h : SignedThrough rule ctx d wit l key) :
    Carries rule ctx d wit key :=
  ⟨l, h⟩

/-- The leaf of a spend is a leaf of the output. -/
theorem SignedThrough.mem_leaves (h : SignedThrough rule ctx d wit l key) : l ∈ d.leaves := by
  obtain ⟨_, ⟨_, hmem, -⟩, -⟩ := h
  exact Output.mem_leaves_of_mem_proofs hmem

/-- An item accepted under a key is an item of the witness. -/
theorem mem_of_via {items : List (List UInt8)} {item : List UInt8}
    (hvia : Via rule d wit l items) (hmem : item ∈ items) : item ∈ wit := by
  obtain ⟨proof, -, rfl⟩ := hvia
  exact List.mem_append_left _ hmem

/-- **A carried P-521 signature, written out.** A spend that carries a
signature under a 66-byte key has, among the items of the witness, a P-521
signature item that the rule's P-521 verification accepts under that key on
the message of the spending transaction for the leaf the spend goes
through. This is the statement to which a reader attaches unforgeability of
P-521 Schnorr under the key. -/
theorem SignedThrough.p521 (h : SignedThrough rule ctx d wit l key) (hkey : key.length = 66) :
    ∃ item ∈ wit, VerifiesP521 rule ctx l item key := by
  obtain ⟨items, hvia, item, hmem, hsig⟩ := h
  exact ⟨item, mem_of_via hvia hmem, (signed_p521_iff hkey).mp hsig⟩

/-- **A carried SHRINCS signature, written out.** A spend that carries a
signature under a 48-byte key goes through a PQC leaf and has, among the
items of the witness, a SHRINCS signature item that the rule's SHRINCS
verification accepts under that key on the message of the spending
transaction for that leaf. This is the statement to which a reader attaches
unforgeability of SHRINCS under the key. -/
theorem SignedThrough.shrincs (h : SignedThrough rule ctx d wit l key) (hkey : key.length = 48) :
    l.kind = .pqc ∧ ∃ item ∈ wit, VerifiesShrincs rule ctx l item key := by
  obtain ⟨items, hvia, item, hmem, hsig⟩ := h
  obtain ⟨hkind, hv⟩ := (signed_shrincs_iff hkey).mp hsig
  exact ⟨hkind, item, mem_of_via hvia hmem, hv⟩

/-! ## The two lock-time checks, written out -/

/-- **The relative lock is satisfied** by the spending transaction, as
BIP68 and BIP112 state it for an operand `n`: the input under verification
exists, the transaction's version is at least 2, the input's sequence has
its disable bit clear, the masked operand and the masked sequence are of
the same type (both heights or both times), and the masked operand is at
most the masked sequence. -/
def SequenceMet (ctx : SpendContext) (n : Nat) : Prop :=
  ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
    input.sequence.toNat.testBit 31 = false ∧
    ((input.sequence.toNat &&& SpendContext.sequenceLockTimeMask <
          SpendContext.sequenceLockTimeTypeFlag ∧
        n &&& SpendContext.sequenceLockTimeMask < SpendContext.sequenceLockTimeTypeFlag) ∨
      (SpendContext.sequenceLockTimeTypeFlag ≤
          input.sequence.toNat &&& SpendContext.sequenceLockTimeMask ∧
        SpendContext.sequenceLockTimeTypeFlag ≤ n &&& SpendContext.sequenceLockTimeMask)) ∧
    n &&& SpendContext.sequenceLockTimeMask ≤
      input.sequence.toNat &&& SpendContext.sequenceLockTimeMask

/-- **The absolute lock is satisfied** by the spending transaction, as
BIP65 states it for an operand `n`: the input under verification exists and
its sequence is not final, the operand and the transaction's lock time are
of the same kind (both heights or both times), and the operand is at most
the transaction's lock time. -/
def LockTimeMet (ctx : SpendContext) (n : Nat) : Prop :=
  ∃ input, ctx.input = some input ∧ input.sequence ≠ 0xffffffff ∧
    ((ctx.tx.body.lockTime.toNat < 500000000 ∧ n < 500000000) ∨
      (500000000 ≤ ctx.tx.body.lockTime.toNat ∧ 500000000 ≤ n)) ∧
    n ≤ ctx.tx.body.lockTime.toNat

/-- `SequenceMet` is btclean's `CheckSequence` on the spend. -/
theorem checkSequence_iff (ctx : SpendContext) (n : Nat) :
    ctx.checkSequence (n : Int) = true ↔ SequenceMet ctx n := by
  unfold SpendContext.checkSequence SequenceMet
  cases hin : ctx.input with
  | none => simp
  | some input =>
    simp only [Int.toNat_natCast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Option.some.injEq, exists_eq_left']
    tauto

/-- The sequence check of a spend through any leaf is the check of the
spending transaction, whatever the leaf. -/
theorem sequenceOk_iff (rule : Rule) (ctx : SpendContext) (l : Leaf) (n : Nat) :
    (Output.leafEnv rule ctx l).sequenceOk n = true ↔ SequenceMet ctx n :=
  checkSequence_iff ctx n

/-- `LockTimeMet` is btclean's `CheckLockTime` on the spend. -/
theorem checkLockTime_iff (ctx : SpendContext) (n : Nat) :
    ctx.checkLockTime (n : Int) = true ↔ LockTimeMet ctx n := by
  unfold SpendContext.checkLockTime LockTimeMet SpendContext.lockTimeThreshold
  cases hin : ctx.input with
  | none => simp
  | some input =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨hk, hle⟩, hseq⟩
      exact ⟨hseq, by omega, by omega⟩
    · rintro ⟨hseq, hk, hle⟩
      exact ⟨⟨by omega, by omega⟩, hseq⟩

/-- The lock-time check of a spend through any leaf is the check of the
spending transaction, whatever the leaf. -/
theorem lockTimeOk_iff (rule : Rule) (ctx : SpendContext) (l : Leaf) (n : Nat) :
    (Output.leafEnv rule ctx l).lockTimeOk n = true ↔ LockTimeMet ctx n :=
  checkLockTime_iff ctx n

/-- A relative lock of fewer than `2 ^ 16` blocks, the form `to_self_delay`
takes: the input's masked sequence is a height and is at least the lock. -/
theorem SequenceMet.blocks {ctx : SpendContext} {n : Nat} (h : SequenceMet ctx n)
    (hn : n < 2 ^ 16) :
    ∃ input, ctx.input = some input ∧ 2 ≤ ctx.tx.body.version ∧
      input.sequence.toNat.testBit 31 = false ∧
      input.sequence.toNat &&& 0x40ffff < 0x400000 ∧ n ≤ input.sequence.toNat &&& 0x40ffff := by
  have hmask : n &&& 0x40ffff = n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 16
    · have : (0x40ffff : Nat).testBit i = true := by
        interval_cases i <;> rfl
      simp [this]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  obtain ⟨input, hin, hv, hbit, htype, hle⟩ := h
  simp only [SpendContext.sequenceLockTimeMask, SpendContext.sequenceLockTimeTypeFlag,
    hmask] at htype hle
  refine ⟨input, hin, hv, hbit, ?_, hle⟩
  rcases htype with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · omega

end PqChain.Props
