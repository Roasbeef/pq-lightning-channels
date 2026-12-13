import LeanScript.Pq.Signers

/-!
  # The fragments the channel scripts add to the base-layer library

  **The base layer is a proposal with no BIP text**, and nothing here says
  the channel is secure.

  btclean's `LeanScript.Pq` gives the signature checks, the lock-time ending
  and the hash lock with no size check that the revocation leaves use. The
  HTLC leaves of document 3 (sections 4.4 and 4.5) check the size of the
  preimage as well, in two places:

  * `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUALVERIFY` at
    the start of `received_success_ecc` and `received_success_hybrid`. This
    is `Frag.sizedHashVerify`, a verify fragment defined here with its two
    run proofs, as the library's README says a downstream package may.
  * `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash> OP_EQUAL` at the end
    of `offered_success_ecc` and `offered_success_hybrid`. This is
    `Tail.sizedHash`, the library's standard hash-lock condition used as a
    final fragment through `Tail.ofCond`.

  Checked claims:
  * `size_run_eq_ok_iff`: every successful run of `OP_SIZE 32
    OP_EQUALVERIFY` from a ready state had a 32-byte top item and left the
    stack as it was, and nothing else.
  * `Leaf.eval_sizedHashVerify_cons`, `Leaf.eval_sizedHash_nil`: the
    meaning of a leaf that starts or ends with the sized hash lock.
  * `Leaf.eval_sig_cons_nil`: the meaning of a leaf that is one signature
    check, restated with the `Signed` shorthand.
-/

namespace PqChain.Script

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq LeanScript
  LeanScript.Pq

/-- A non-empty signature item that the spend accepts under a key. -/
def Signed (env : Env) (sig key : List UInt8) : Prop := sig ≠ [] ∧ env.sigOk sig key = true

private theorem byte_size : Opcode.ofByte 0x82 = .size := rfl
private theorem byte_equalVerify : Opcode.ofByte 0x88 = .equal true := rfl

private theorem encode_eq_32 (n : Nat) : ScriptNum.encode n = [0x20] ↔ n = 32 := by
  have h32 : ScriptNum.encode 32 = [0x20] := by decide +kernel
  constructor
  · intro h
    rw [← h32] at h
    exact_mod_cast ScriptNum.encode_injective h
  · rintro rfl; exact h32

/-- `OP_SIZE 32 OP_EQUALVERIFY`: the size check of a 32-byte preimage. -/
def sizeTokens : List Token := [opToken 0x82, pushToken [0x20], opToken 0x88]

/-- The size check asks for no signature. -/
theorem sizeTokens_sigFree : SigFree sizeTokens := by
  intro t ht
  simp only [sizeTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> rfl

/-- Every successful run of `OP_SIZE 32 OP_EQUALVERIFY` from a ready state,
and nothing else: the top item is 32 bytes, there was room for two more
elements, and the stack is left as it was. -/
theorem size_run_eq_ok_iff {ctx : Context} (hctx : TapContext ctx) {s s' : ExecState}
    (hs : Ready s) :
    leafRunTokens ctx sizeTokens s = .ok s' ↔
      ∃ x rest, s.stack = x :: rest ∧ s.stack.length + s.altStack.length + 2 ≤ 1000 ∧
        x.length = 32 ∧ s' = { s with opcodePosition := s.opcodePosition + 3 } := by
  have hv := hctx.1
  rw [leafRunTokens_eq_runTokens ctx sizeTokens_sigFree]
  unfold sizeTokens
  constructor
  · intro h
    -- OP_SIZE
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₁, h₁, h⟩ := h
    obtain ⟨x₁, hx₁, rfl, -⟩ := step_ok_inv h₁ hv hs.1 (by simp) rfl
    simp only [byte_size, execute] at hx₁
    split at hx₁
    · cases hx₁
    rename_i x rest hst
    cases hx₁
    -- <32>
    rw [runTokens_cons, bind_eq_ok] at h
    obtain ⟨s₂, h₂, h⟩ := h
    obtain ⟨x₂, hx₂, rfl, hroom⟩ := step_ok_inv h₂ hv hs.1
      (by simp [pushToken]) (pushToken_notDisabled (by simp))
    rw [execute_pushToken (data := [0x20]) ctx 0 (by simp)] at hx₂
    cases hx₂
    simp only [push, List.length_cons, hst] at hroom
    -- OP_EQUALVERIFY
    rw [runTokens_singleton] at h
    obtain ⟨x₃, hx₃, rfl, -⟩ := step_ok_inv h hv hs.1 (by simp) rfl
    simp only [byte_equalVerify, execute, equal, push, ite_true] at hx₃
    have hsz : ScriptNum.encode (x.length : Int) = [0x20] := by
      by_contra hne
      simp [hne] at hx₃
    have hx : x.length = 32 := (encode_eq_32 x.length).mp hsz
    simp only [hsz, ite_true, Except.ok.injEq] at hx₃
    subst hx₃
    refine ⟨x, rest, hst, ?_, hx, ?_⟩
    · simp only [hst, List.length_cons]; omega
    · simp
  · rintro ⟨x, rest, hstack, hroom, hx, rfl⟩
    have hlen := congrArg List.length hstack
    simp only [List.length_cons] at hlen
    have h20 : ScriptNum.encode (x.length : Int) = [0x20] := by
      rw [hx]; exact (encode_eq_32 32).mpr rfl
    set s₁ : ExecState := { s with stack := [0x20] :: s.stack,
                                   opcodePosition := s.opcodePosition + 1 }
    have h₁ : step ctx (opToken 0x82) 0 s = .ok s₁ := by
      rw [step_of_execute (s₁ := push [0x20] s) hv hs.1 (by simp) rfl
        (by simp [byte_size, execute, hstack, h20])]
      exact checkStackSize_of_le (by simp [push]; omega)
    set s₂ : ExecState := { s₁ with stack := [0x20] :: s₁.stack,
                                    opcodePosition := s₁.opcodePosition + 1 }
    have h₂ : step ctx (pushToken [0x20]) 0 s₁ = .ok s₂ := by
      rw [step_of_execute (s := s₁) hv hs.1 (by simp [pushToken])
        (pushToken_notDisabled (by simp)) (execute_pushToken ctx 0 (by simp) s₁)]
      exact checkStackSize_of_le (by simp [push, s₁]; omega)
    have h₃ : step ctx (opToken 0x88) 0 s₂ =
        .ok { s with opcodePosition := s.opcodePosition + 3 } := by
      rw [step_of_execute (s := s₂) (s₁ := { s₂ with stack := s.stack }) hv hs.1
        (by simp) rfl (by simp [byte_equalVerify, execute, equal, s₂, s₁])]
      exact checkStackSize_of_le (by simp [s₂, s₁]; omega)
    rw [runTokens_cons, h₁]; simp only [bind, Except.bind]
    rw [runTokens_cons, h₂]; simp only [bind, Except.bind]
    rw [runTokens_singleton, h₃]

namespace Frag

/-- `OP_SIZE 32 OP_EQUALVERIFY fn <digest> OP_EQUALVERIFY`: one 32-byte item
that hashes to the digest. -/
def sizedHashVerify (fn : HashFn) (digest : List UInt8) (hdig : digest.length ≤ 75) :
    LeanScript.Pq.Frag where
  tokens := sizeTokens ++ [opToken fn.opcode, pushToken digest, opToken 0x88]
  eval _ w := ∃ x, w = [x] ∧ x.length = 32 ∧ fn.apply x = digest
  peak := 2
  satisfy _ m :=
    (m.preimages.find? fun x => x.length == 32 && fn.apply x == digest).map fun x => [x]
  direct := by
    intro t ht
    rw [List.mem_append] at ht
    rcases ht with ht | ht
    · simp only [sizeTokens, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide
    · exact (LeanScript.Pq.Frag.hashVerify fn digest hdig).direct t ht
  satisfy_sound := by
    intro env m w h
    cases hf : m.preimages.find? fun x => x.length == 32 && fn.apply x == digest with
    | none => simp [hf] at h
    | some x =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h
      have := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨x, rfl, this.1, this.2⟩
  run_complete := by
    rintro ctx s w rest hctx - ⟨x, rfl, hx, hd⟩ hs hstack hroom -
    have hstack' : s.stack = x :: rest := by simpa using hstack
    refine ⟨{ s with stack := rest, opcodePosition := s.opcodePosition + 3 + 3 },
      leafRunTokens_append_eq_ok.mpr ⟨{ s with opcodePosition := s.opcodePosition + 3 },
        (size_run_eq_ok_iff hctx hs).mpr ⟨x, rest, hstack', hroom, hx, rfl⟩,
        (hash_run_eq_ok_iff hctx fn hdig (s := { s with opcodePosition := s.opcodePosition + 3 })
          ⟨hs.1, hs.2⟩).mpr ⟨x, rest, hstack', by simp only; omega, hd, rfl⟩⟩,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp⟩
  run_sound := by
    intro ctx s s' hctx hs _ h
    obtain ⟨s₁, h₁, h₂⟩ := leafRunTokens_append_eq_ok.mp h
    obtain ⟨x, rest, hstack, -, hx, rfl⟩ := (size_run_eq_ok_iff hctx hs).mp h₁
    obtain ⟨y, rest', hstack', -, hd, rfl⟩ :=
      (hash_run_eq_ok_iff hctx fn hdig (s := { s with opcodePosition := s.opcodePosition + 3 })
        ⟨hs.1, hs.2⟩).mp h₂
    simp only [hstack, List.cons.injEq] at hstack'
    obtain ⟨rfl, rfl⟩ := hstack'
    exact ⟨[x], rest, hstack, ⟨x, rfl, hx, hd⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

end Frag

namespace Tail

private theorem hash_sigFree (fn : HashFn) :
    sigFreeOp (Opcode.ofByte (opToken fn.opcode).opcode) = true := by
  cases fn <;> rfl

/-- `OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <digest> OP_EQUAL` as the end of a
script: one 32-byte item, and the result is whether it hashes to the
digest. It is the standard hash-lock condition of the library. -/
def sizedHash (digest : List UInt8) (hdig : digest.length = 32) : LeanScript.Pq.Tail :=
  LeanScript.Pq.Tail.ofCond (.prim (.hash .sha256 digest))
    (by simp [Cond.wellFormed, Prim.spec, Prim.wellFormed, HashFn.digestLength, hdig])
    (by
      intro t ht
      simp only [Cond.tokens, Prim.spec, Prim.tokens, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact hash_sigFree .sha256
      · exact pushToken_sigFree (by omega)
      · rfl)

end Tail

namespace Leaf

open LeanScript.Pq (Leaf)

/-- A leaf that starts with the sized hash lock holds exactly when the top
item is 32 bytes, hashes to the digest, and the rest of the leaf holds on
the remaining items. -/
theorem eval_sizedHashVerify_cons {kind : LeafKind} {fn : HashFn} {digest : List UInt8}
    {hdig : digest.length ≤ 75} {fs : List LeanScript.Pq.Frag} {t : LeanScript.Pq.Tail}
    {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind (Frag.sizedHashVerify fn digest hdig :: fs) t).Eval env w ↔
      ∃ x wr, w = x :: wr ∧ x.length = 32 ∧ fn.apply x = digest ∧
        (Leaf.mk kind fs t).Eval env wr := by
  rw [LeanScript.Pq.Leaf.eval_cons]
  constructor
  · rintro ⟨_, wr, rfl, ⟨x, rfl, hx, hd⟩, hr⟩
    exact ⟨x, wr, rfl, hx, hd, hr⟩
  · rintro ⟨x, wr, rfl, hx, hd, hr⟩
    exact ⟨[x], wr, rfl, ⟨x, rfl, hx, hd⟩, hr⟩

/-- A leaf that is only the sized hash lock holds exactly on one 32-byte
item that hashes to the digest. -/
theorem eval_sizedHash_nil {kind : LeafKind} {digest : List UInt8} {hdig : digest.length = 32}
    {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind [] (Tail.sizedHash digest hdig)).Eval env w ↔
      ∃ x, w = [x] ∧ x.length = 32 ∧ Sha256.sha256 x = digest := by
  rw [LeanScript.Pq.Leaf.eval_nil]
  constructor
  · rintro ⟨top, ⟨v, ⟨x, rfl, hx, rfl⟩, rfl⟩, ht⟩
    refine ⟨x, rfl, hx, ?_⟩
    by_contra hne
    have : decide (HashFn.sha256.apply x = digest) = false := decide_eq_false hne
    rw [this] at ht
    exact absurd ht (by decide)
  · rintro ⟨x, rfl, hx, hd⟩
    refine ⟨[1], ⟨true, ⟨x, rfl, hx, by simp [HashFn.apply, hd]⟩, rfl⟩, by decide⟩

/-- A leaf that starts with `<key> OP_CHECKSIGVERIFY` holds exactly when the
top item is signed for the key and the rest of the leaf holds. -/
theorem eval_signed_cons {kind : LeafKind} {key : List UInt8} {hkey : key.length ≤ 75}
    {hne : key ≠ []} {fs : List LeanScript.Pq.Frag} {t : LeanScript.Pq.Tail} {env : Env}
    {w : List (List UInt8)} :
    (Leaf.mk kind (LeanScript.Pq.Frag.sigVerify key hkey hne :: fs) t).Eval env w ↔
      ∃ sig wr, w = sig :: wr ∧ Signed env sig key ∧ (Leaf.mk kind fs t).Eval env wr := by
  rw [LeanScript.Pq.Leaf.eval_sigVerify_cons]
  simp only [Signed, and_assoc]

/-- A leaf that is only `<key> OP_CHECKSIG` holds exactly on one item signed
for the key. -/
theorem eval_signed_nil {kind : LeafKind} {key : List UInt8} {hkey : key.length ≤ 75}
    {hne : key ≠ []} {env : Env} {w : List (List UInt8)} :
    (Leaf.mk kind [] (LeanScript.Pq.Tail.sig key hkey hne)).Eval env w ↔
      ∃ sig, w = [sig] ∧ Signed env sig key := by
  rw [LeanScript.Pq.Leaf.eval_sig_nil]
  simp only [Signed]

end Leaf

end PqChain.Script
