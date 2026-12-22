import PqGoose.Script.TreeRep
/-!
  # The `pqscript` tree builders

  A Goose triple for each builder of `pqscript/trees.go`. Each takes a
  relation between the Go receiver and PqChain's keys (`FundingKeysRep`,
  `PaymentKeysRep`, `CommitKeysRep`, and for the payment hash and the
  expiry an equation on the argument) and gives the returned `Tree`'s
  leaves as the requirement lists of `PqGoose.Script.LeavesPure`
  (`LeavesOf`), in the order the Go code and PqChain's output tree use.

  The `*TreeRep` theorems then state the result as `TreeRep tv d` for the
  PqChain output `d`: `Tree` for `FundingKeys.output` and
  `PaymentKeys.output`, `ToLocal` for `toLocalOutput`, `SecondLevel` for
  `secondLevel`, and the four HTLC and PTLC builders for `offeredHtlc`,
  `receivedHtlc`, `offeredPtlc` and `receivedPtlc`. `wpToRemote` gives the
  payment keys `ToRemote` returns, and `toRemote_rep` relates them to
  `toRemote`. With `wpRootTreeRep` and `wpScriptPubKeyTreeRep` this gives the
  root and output script of each tree.

  `FundingKeys.Tree` hashes `P_agg` for its hybrid leaf, so its triples take
  the `Sum256Contract`. No other builder hashes, so no other triple here takes
  a contract.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Perennial
namespace PqGoose

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.pq_lightning_channels

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics] [encoding.binary.Assumptions] [pqscript.Assumptions] [bytes.Assumptions]

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
theorem wpSig (key : GoSlice) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.sig [])) (Val #key))
    {{ RET #(pqscript.Req.mk (W8 0) key (zero_val _) (zero_val _)); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
theorem wpHash (d : GoArray w8 32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.hash [])) (Val #d))
    {{ RET #(pqscript.Req.mk (W8 1) (zero_val _) d (zero_val _)); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
theorem wpHashUnsized (d : GoArray w8 32) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.hashUnsized [])) (Val #d))
    {{ RET #(pqscript.Req.mk (W8 2) (zero_val _) d (zero_val _)); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
theorem wpOlder (l : pqscript.LockValue) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.older [])) (Val #l))
    {{ RET #(pqscript.Req.mk (W8 3) (zero_val _) (zero_val _) l); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
theorem wpAfter (l : pqscript.LockValue) :
    {{ (True : IProp GF) }}
      (App (Val #(functions pqscript.after [])) (Val #l))
    {{ RET #(pqscript.Req.mk (W8 4) (zero_val _) (zero_val _) l); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

omit [encoding.binary.Assumptions] [bytes.Assumptions] in
/-- `sigByHash(key)` holds the key's slice and its SHA-256. -/
theorem wpSigByHash (Sum : Sum256Contract GF) (key : GoSlice) (k : List w8) :
    {{ (key ↦*□ k : IProp GF) }}
      (App (Val #(functions pqscript.sigByHash [])) (Val #key))
    {{ RET #(pqscript.Req.mk (W8 5) key
        (array.mk 32 (ofU8 (BtcLean.Sha256.sha256 (toU8 k)))) (zero_val _)); True }} := by
  wp_start as #Hk
  wp_auto
  wp_apply (Sum key k DFrac.discard) $$ [] as -
  · iexact Hk
  try wp_auto
  iapply HΦ
  itrivial

omit [pqscript.Assumptions] [encoding.binary.Assumptions] [bytes.Assumptions] in
/-- A persistent points-to of an array of `n` elements that holds `vs`
gives a persistent full slice over it. -/
theorem slice_array_discard {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (l : Loc) (n : Int) (a : GoArray V n) (vs : List V) (hvs : a.arr = vs) (hn : n < 2 ^ 63) :
    (typedPointsto l a DFrac.discard : IProp GF) ⊢ slice.mk l (W64 n) (W64 n) ↦*□ vs := by
  obtain ⟨arr⟩ := a
  subst hvs
  iintro #H
  icases array_len _ _ _ _ $$ H with %Hn
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  have : sint.Z (W64 n) = n := by word
  simp only
  rw [this]
  iframe H
  ipureintro; omega

omit [GooseSemantics] [pqscript.Assumptions] [encoding.binary.Assumptions] [bytes.Assumptions] in
/-- The slice `a[0:n]` of an array at `l`, as the translation writes it, is
the full slice over `l`. -/
theorem slice_arrayIndexRef_zero (l : Loc) (n : Int) :
    slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) l) (W64 n - W64 0) (W64 n - W64 0) =
      slice.mk l (W64 n) (W64 n) := by
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]; simp

section snat
omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
/-! The indices a slice literal's elements are stored at. -/
theorem snat1 : sint.nat (W64 (0 + 1)) = 1 := rfl
theorem snat2 : sint.nat (W64 (0 + 1 + 1)) = 2 := rfl
theorem snat3 : sint.nat (W64 (0 + 1 + 1 + 1)) = 3 := rfl
theorem snat4 : sint.nat (W64 (0 + 1 + 1 + 1 + 1)) = 4 := rfl
theorem snat5 : sint.nat (W64 (0 + 1 + 1 + 1 + 1 + 1)) = 5 := rfl
end snat

set_option hygiene false in
/-- Call the requirement constructor the translation reaches next. -/
macro "req_step" : tactic => `(tactic| (
  try rw [slice_arrayIndexRef_zero]
  first
    | wp_apply (wpSig _)
    | wp_apply (wpHash _)
    | wp_apply (wpHashUnsized _)
    | wp_apply (wpOlder _)
    | wp_apply (wpAfter _)
  try wp_auto))

set_option hygiene false in
/-- Allocate a slice literal and keep it read-only as `$h`. -/
macro "lit_step" V:term:max h:ident : tactic => `(tactic| (
  wp_apply wp_slice_literal (V := $V) _
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨$h:ident, -⟩
  imod ownSlice_persist _ _ _ $$ $h:ident with #$h:ident
  try wp_auto))

set_option hygiene false in
/-- Read-only access to the key field `$acc` of the receiver, as a slice
`$H` over its bytes `$vs` (`$h : field.arr = $vs`). -/
macro "key_field" acc:term:max n:num h:term:max H:ident : tactic => `(tactic| (
  icases ($acc DFrac.discard).access_strict $$ Hk with ⟨#Hfield, -⟩
  ihave #$H:ident := slice_array_discard (GF := GF) _ $n _ _ $h (by decide) $$ Hfield
  iclear Hfield))

set_option hygiene false in
/-- One `ReqRep`: a signature by `iassumption` on the key slices, or a
pure requirement from `$facts`. -/
macro "req_one" : tactic => `(tactic| first
  | (iapply reqRep_sig _ _ rfl; iassumption)
  | (iapply reqRep_hash
     exact ⟨rfl, by first | rw [← hph] | rw [← hk.perCommitmentHash],
       Subtype.property (p := fun bs : List UInt8 => bs.length = 32) _⟩)
  | (iapply reqRep_hashUnsized
     exact ⟨rfl, by first | rw [← hph] | rw [← hk.perCommitmentHash],
       Subtype.property (p := fun bs : List UInt8 => bs.length = 32) _⟩)
  | (iapply reqRep_sigByHash _ _ _ ⟨rfl, by rw [toU8_ofU8],
       BtcLean.Sha256.sha256_length _⟩; iassumption)
  | (iapply reqRep_older; exact ⟨rfl, by first | exact hk.toSelfDelay | exact hexp⟩)
  | (iapply reqRep_after; exact ⟨rfl, by first | exact hk.toSelfDelay | exact hexp⟩))

set_option hygiene false in
/-- A `ReqsRep` of literal lists, entry by entry. -/
macro "reqs_tac" : tactic => `(tactic| (
  repeat (iapply reqsRep_cons; isplitr; · req_one)
  iapply reqsRep_nil))

/-- Normalize the `List.set` chains a slice literal's evaluation leaves. -/
macro "set_norm" : tactic => `(tactic| (
  try simp only [snat1, snat2, snat3, snat4, snat5, List.set]))

set_option hygiene false in
/-- A `LeavesRep` of literal lists, leaf by leaf. -/
macro "leaves_tac" : tactic => `(tactic| (
  repeat (iapply leavesRep_cons; isplitr; · iassumption
          isplitr; · first | iassumption | reqs_tac)
  iapply leavesRep_nil))

/-- The Go funding keys hold the bytes of PqChain's. -/
structure FundingKeysRep (fv : pqscript.FundingKeys) (f : PqChain.Script.FundingKeys) : Prop where
  pAgg : fv.PAgg'.arr = ofU8 f.pAgg.1
  pq1 : fv.PQ1'.arr = ofU8 f.pq1.1
  pq2 : fv.PQ2'.arr = ofU8 f.pq2.1

theorem wpFundingKeysTree (Sum : Sum256Contract GF) (fv : pqscript.FundingKeys) (f : PqChain.Script.FundingKeys)
    (hf : FundingKeysRep fv f) :
    {{ (True : IProp GF) }}
      (App (Val (fv @!! pqscript.FundingKeys.ty @!! go!"Tree")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds2 (_root_.PqGoose.Script.fundingReqs f) }} := by
  wp_start as -
  wp_auto
  imod (typedPointsto_dfractional (GF := GF) f_ptr fv).dfractional_persist (DFrac.own 1) $$ f
    with #Hk
  key_field (pqscript.FundingKeys.FundingKeys_access_load_PAgg (GF := GF) f_ptr fv) 66 hf.pAgg Hs1
  key_field (pqscript.FundingKeys.FundingKeys_access_load_PQ1 (GF := GF) f_ptr fv) 48 hf.pq1 Hs2
  key_field (pqscript.FundingKeys.FundingKeys_access_load_PQ2 (GF := GF) f_ptr fv) 48 hf.pq2 Hs3
  req_step
  lit_step pqscript.Req Hr1
  rw [slice_arrayIndexRef_zero]
  wp_apply (wpSigByHash Sum _ _) $$ [] as -
  · iexact Hs1
  try wp_auto
  req_step
  req_step
  lit_step pqscript.Req Hr2
  lit_step pqscript.Leaf Hl
  iapply HΦ
  iunfold LeavesOf
  iexists _
  isplitr
  · iexact Hl
  set_norm
  isplitr
  · simp only [_root_.PqGoose.Script.fundingReqs]
    leaves_tac
  ipureintro; rfl

/-- The Go payment keys hold the bytes of PqChain's. -/
structure PaymentKeysRep (pv : pqscript.PaymentKeys) (p : PqChain.Script.PaymentKeys) : Prop where
  key : pv.Key'.arr = ofU8 p.key.1
  pqKey : pv.PQKey'.arr = ofU8 p.pqKey.1

theorem wpPaymentKeysTree (pv : pqscript.PaymentKeys) (p : PqChain.Script.PaymentKeys)
    (hp : PaymentKeysRep pv p) :
    {{ (True : IProp GF) }}
      (App (Val (pv @!! pqscript.PaymentKeys.ty @!! go!"Tree")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds2 (_root_.PqGoose.Script.paymentReqs p) }} := by
  wp_start as -
  wp_auto
  imod (typedPointsto_dfractional (GF := GF) p_ptr pv).dfractional_persist (DFrac.own 1) $$ p
    with #Hk
  key_field (pqscript.PaymentKeys.PaymentKeys_access_load_Key (GF := GF) p_ptr pv) 66 hp.key Hs1
  key_field (pqscript.PaymentKeys.PaymentKeys_access_load_PQKey (GF := GF) p_ptr pv) 48 hp.pqKey
    Hs2
  req_step
  lit_step pqscript.Req Hr1
  req_step
  req_step
  lit_step pqscript.Req Hr2
  lit_step pqscript.Leaf Hl
  iapply HΦ
  iunfold LeavesOf
  iexists _
  isplitr
  · iexact Hl
  set_norm
  isplitr
  · simp only [_root_.PqGoose.Script.paymentReqs]
    leaves_tac
  ipureintro; rfl

/-- The Go commitment keys hold the bytes and values of PqChain's. -/
structure CommitKeysRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) : Prop where
  localDelayed : kv.LocalDelayed'.arr = ofU8 k.localDelayed.1
  revocation : kv.Revocation'.arr = ofU8 k.revocation.1
  remotePayment : kv.RemotePayment'.arr = ofU8 k.remotePayment.1
  localHtlc : kv.LocalHtlc'.arr = ofU8 k.localHtlc.1
  remoteHtlc : kv.RemoteHtlc'.arr = ofU8 k.remoteHtlc.1
  localPqDelayed : kv.LocalPqDelayed'.arr = ofU8 k.localPqDelayed.1
  remotePqRevocation : kv.RemotePqRevocation'.arr = ofU8 k.remotePqRevocation.1
  remotePqPayment : kv.RemotePqPayment'.arr = ofU8 k.remotePqPayment.1
  localPqHtlc : kv.LocalPqHtlc'.arr = ofU8 k.localPqHtlc.1
  remotePqHtlc : kv.RemotePqHtlc'.arr = ofU8 k.remotePqHtlc.1
  perCommitmentHash : kv.PerCommitmentHash'.arr = ofU8 k.perCommitmentHash.1
  toSelfDelay : kv.ToSelfDelay'.n'.toNat = k.toSelfDelay.1

set_option hygiene false in
/-- Read-only slices over every key field of the receiver `k_ptr`. -/
macro "commit_fields" : tactic => `(tactic| (
  imod (typedPointsto_dfractional (GF := GF) k_ptr kv).dfractional_persist (DFrac.own 1) $$ k
    with #Hk
  key_field (pqscript.CommitKeys.CommitKeys_access_load_LocalDelayed (GF := GF) k_ptr kv) 66
    hk.localDelayed HsLocalDelayed
  key_field (pqscript.CommitKeys.CommitKeys_access_load_Revocation (GF := GF) k_ptr kv) 66
    hk.revocation HsRevocation
  key_field (pqscript.CommitKeys.CommitKeys_access_load_RemotePayment (GF := GF) k_ptr kv) 66
    hk.remotePayment HsRemotePayment
  key_field (pqscript.CommitKeys.CommitKeys_access_load_LocalHtlc (GF := GF) k_ptr kv) 66
    hk.localHtlc HsLocalHtlc
  key_field (pqscript.CommitKeys.CommitKeys_access_load_RemoteHtlc (GF := GF) k_ptr kv) 66
    hk.remoteHtlc HsRemoteHtlc
  key_field (pqscript.CommitKeys.CommitKeys_access_load_LocalPqDelayed (GF := GF) k_ptr kv) 48
    hk.localPqDelayed HsLocalPqDelayed
  key_field (pqscript.CommitKeys.CommitKeys_access_load_RemotePqRevocation (GF := GF) k_ptr kv) 48
    hk.remotePqRevocation HsRemotePqRevocation
  key_field (pqscript.CommitKeys.CommitKeys_access_load_RemotePqPayment (GF := GF) k_ptr kv) 48
    hk.remotePqPayment HsRemotePqPayment
  key_field (pqscript.CommitKeys.CommitKeys_access_load_LocalPqHtlc (GF := GF) k_ptr kv) 48
    hk.localPqHtlc HsLocalPqHtlc
  key_field (pqscript.CommitKeys.CommitKeys_access_load_RemotePqHtlc (GF := GF) k_ptr kv) 48
    hk.remotePqHtlc HsRemotePqHtlc
  icases (pqscript.CommitKeys.CommitKeys_access_load_PerCommitmentHash (GF := GF) k_ptr kv
    DFrac.discard).access_strict $$ Hk with ⟨#HfHash, -⟩
  icases (pqscript.CommitKeys.CommitKeys_access_load_ToSelfDelay (GF := GF) k_ptr kv
    DFrac.discard).access_strict $$ Hk with ⟨#HfDelay, -⟩))

/-- A leaf the Go code returns, of kind `kb`, whose requirements hold
`rs`. -/
noncomputable def LeafOf (l : pqscript.Leaf) (kb : w8) (rs : List _root_.PqGoose.Script.Req) :
    IProp GF :=
  iprop(⌜l.Kind' = kb⌝ ∗ ∃ gs, l.Reqs' ↦*□ gs ∗ ReqsRep gs rs)

theorem wpRevokeEcc (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (name : GoString) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"revokeEcc")) (Val #name))
    {{ (l : pqscript.Leaf), RET #l; LeafOf l (W8 0) (_root_.PqGoose.Script.revokeEccReqs k) }} := by
  wp_start as -
  wp_auto
  commit_fields
  req_step
  lit_step pqscript.Req Hr1
  iapply HΦ
  iunfold LeafOf
  isplitr
  · ipureintro; rfl
  iexists _
  isplitr
  · iexact Hr1
  set_norm
  simp only [_root_.PqGoose.Script.revokeEccReqs]
  reqs_tac

theorem wpRevokeHybrid (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (name : GoString) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"revokeHybrid")) (Val #name))
    {{ (l : pqscript.Leaf), RET #l;
        LeafOf l (W8 1) (_root_.PqGoose.Script.revokeHybridReqs k) }} := by
  wp_start as -
  wp_auto
  commit_fields
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr1
  iapply HΦ
  iunfold LeafOf
  isplitr
  · ipureintro; rfl
  iexists _
  isplitr
  · iexact Hr1
  set_norm
  simp only [_root_.PqGoose.Script.revokeHybridReqs]
  reqs_tac

set_option hygiene false in
/-- Call `k.revokeEcc` through the receiver pointer, keeping the leaf's
kind as `hkE` and its requirements as `HsE` and `HrE`. -/
macro "revoke_ecc_step" : tactic => `(tactic| (
  rw [method_unfold]
  wp_auto
  wp_apply (wpRevokeEcc kv k hk _) as %lrE HlrE
  iunfold LeafOf at HlrE
  icases HlrE with ⟨%hkE, %gsE, #HsE, #HrE⟩
  try wp_auto))

set_option hygiene false in
/-- Call `k.revokeHybrid` through the receiver pointer, keeping the leaf's
kind as `hkH` and its requirements as `HsH` and `HrH`. -/
macro "revoke_hybrid_step" : tactic => `(tactic| (
  rw [method_unfold]
  wp_auto
  wp_apply (wpRevokeHybrid kv k hk _) as %lrH HlrH
  iunfold LeafOf at HlrH
  icases HlrH with ⟨%hkH, %gsH, #HsH, #HrH⟩
  try wp_auto))

set_option hygiene false in
/-- The end of a tree builder: the leaves slice `Hl` holds the leaves of
`$defs`. -/
macro "tree_post" "[" defs:ident,* "]" : tactic => `(tactic| (
  iapply HΦ
  iunfold LeavesOf
  iexists _
  isplitr
  · iexact Hl
  set_norm
  isplitr
  · simp only [$[$defs:ident],*]
    leaves_tac
  ipureintro
  simp_all [kindByte, _root_.PqGoose.Script.kinds2, _root_.PqGoose.Script.kinds4,
    _root_.PqGoose.Script.kinds6]))

theorem wpToLocal (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ToLocal")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds4 (_root_.PqGoose.Script.toLocalReqs k) }} := by
  wp_start as -
  wp_auto
  commit_fields
  req_step
  req_step
  lit_step pqscript.Req Hr1
  req_step
  lit_step pqscript.Req Hr2
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr3
  revoke_hybrid_step
  lit_step pqscript.Leaf Hl
  tree_post [_root_.PqGoose.Script.toLocalReqs, _root_.PqGoose.Script.revokeEccReqs]

theorem wpOfferedHtlc (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (ph : GoArray w8 32) (h : BtcLean.Hash256)
    (hph : ph.arr = ofU8 h.1) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"OfferedHtlc")) (Val #ph))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds6 (_root_.PqGoose.Script.offeredHtlcReqs k h) }} := by
  wp_start as -
  wp_auto
  commit_fields
  revoke_ecc_step
  req_step
  req_step
  lit_step pqscript.Req Hr1
  req_step
  req_step
  lit_step pqscript.Req Hr2
  revoke_hybrid_step
  req_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr3
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr4
  lit_step pqscript.Leaf Hl
  tree_post [_root_.PqGoose.Script.offeredHtlcReqs]

theorem wpReceivedHtlc (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (ph : GoArray w8 32) (h : BtcLean.Hash256)
    (hph : ph.arr = ofU8 h.1) (ev : pqscript.LockValue) (e : LeanScript.Pq.LockValue)
    (hexp : ev.n'.toNat = e.1) :
    {{ (True : IProp GF) }}
      (App (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ReceivedHtlc")) (Val #ph)) (Val #ev))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds6
          (_root_.PqGoose.Script.receivedHtlcReqs k h e) }} := by
  wp_start as -
  wp_auto
  commit_fields
  revoke_ecc_step
  req_step
  req_step
  lit_step pqscript.Req Hr1
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr2
  revoke_hybrid_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr3
  req_step
  req_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr4
  lit_step pqscript.Leaf Hl
  tree_post [_root_.PqGoose.Script.receivedHtlcReqs]

theorem wpOfferedPtlc (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"OfferedPtlc")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds6 (_root_.PqGoose.Script.offeredPtlcReqs k) }} := by
  wp_start as -
  wp_auto
  commit_fields
  revoke_ecc_step
  req_step
  req_step
  lit_step pqscript.Req Hr1
  req_step
  req_step
  lit_step pqscript.Req Hr2
  revoke_hybrid_step
  req_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr3
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr4
  lit_step pqscript.Leaf Hl
  tree_post [_root_.PqGoose.Script.offeredPtlcReqs]

theorem wpReceivedPtlc (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) (ev : pqscript.LockValue) (e : LeanScript.Pq.LockValue)
    (hexp : ev.n'.toNat = e.1) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ReceivedPtlc")) (Val #ev))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds6 (_root_.PqGoose.Script.receivedPtlcReqs k e) }} := by
  wp_start as -
  wp_auto
  commit_fields
  revoke_ecc_step
  req_step
  req_step
  lit_step pqscript.Req Hr1
  req_step
  req_step
  lit_step pqscript.Req Hr2
  revoke_hybrid_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr3
  req_step
  req_step
  req_step
  req_step
  lit_step pqscript.Req Hr4
  lit_step pqscript.Leaf Hl
  tree_post [_root_.PqGoose.Script.receivedPtlcReqs]

theorem wpSecondLevel (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"SecondLevel")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv;
        LeavesOf tv _root_.PqGoose.Script.kinds4 (_root_.PqGoose.Script.toLocalReqs k) }} := by
  wp_start as -
  wp_auto
  rw [method_unfold]
  wp_auto
  wp_apply (wpToLocal kv k hk) as %tv #Htv
  try wp_auto
  iapply HΦ
  iexact Htv

theorem wpToRemote (kv : pqscript.CommitKeys) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ToRemote")) (Val #()))
    {{ RET #(pqscript.PaymentKeys.mk kv.RemotePayment' kv.RemotePqPayment'); True }} := by
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

/-- The payment keys `ToRemote` returns stand for PqChain's `toRemote`. -/
theorem toRemote_rep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys)
    (hk : CommitKeysRep kv k) :
    PaymentKeysRep (pqscript.PaymentKeys.mk kv.RemotePayment' kv.RemotePqPayment') k.toRemote :=
  ⟨hk.remotePayment, hk.remotePqPayment⟩

/-! ## The trees are PqChain's outputs -/

/-- The tree the builder returns is the funding output. -/
theorem wpFundingKeysTreeRep (Sum : Sum256Contract GF) (fv : pqscript.FundingKeys)
    (f : PqChain.Script.FundingKeys) (hf : FundingKeysRep fv f) :
    {{ (True : IProp GF) }}
      (App (Val (fv @!! pqscript.FundingKeys.ty @!! go!"Tree")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv f.output }} := by
  wp_start_folded as -
  wp_apply (wpFundingKeysTree Sum fv f hf) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.funding_matches f))
  iexact Htv

/-- The tree the builder returns is the `to_remote` output. -/
theorem wpPaymentKeysTreeRep (pv : pqscript.PaymentKeys) (p : PqChain.Script.PaymentKeys) (hp : PaymentKeysRep pv p) :
    {{ (True : IProp GF) }}
      (App (Val (pv @!! pqscript.PaymentKeys.ty @!! go!"Tree")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv p.output }} := by
  wp_start_folded as -
  wp_apply (wpPaymentKeysTree pv p hp) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.toRemote_matches p))
  iexact Htv

/-- The tree the builder returns is the `to_local` output. -/
theorem wpToLocalTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ToLocal")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv k.toLocalOutput }} := by
  wp_start_folded as -
  wp_apply (wpToLocal kv k hk) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.toLocal_matches k))
  iexact Htv

/-- The tree the builder returns is a second-level output. -/
theorem wpSecondLevelTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"SecondLevel")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv k.secondLevel }} := by
  wp_start_folded as -
  wp_apply (wpSecondLevel kv k hk) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.secondLevel_matches k))
  iexact Htv

/-- The tree the builder returns is the offered HTLC output. -/
theorem wpOfferedHtlcTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (ph : GoArray w8 32) (h : BtcLean.Hash256) (hph : ph.arr = ofU8 h.1) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"OfferedHtlc")) (Val #ph))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv (k.offeredHtlc h) }} := by
  wp_start_folded as -
  wp_apply (wpOfferedHtlc kv k hk ph h hph) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.offeredHtlc_matches k h))
  iexact Htv

/-- The tree the builder returns is the received HTLC output. -/
theorem wpReceivedHtlcTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (ph : GoArray w8 32) (h : BtcLean.Hash256) (hph : ph.arr = ofU8 h.1) (ev : pqscript.LockValue)
    (e : LeanScript.Pq.LockValue) (hexp : ev.n'.toNat = e.1) :
    {{ (True : IProp GF) }}
      (App (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ReceivedHtlc")) (Val #ph)) (Val #ev))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv (k.receivedHtlc h e) }} := by
  wp_start_folded as -
  wp_apply (wpReceivedHtlc kv k hk ph h hph ev e hexp) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.receivedHtlc_matches k h e))
  iexact Htv

/-- The tree the builder returns is the offered PTLC output. -/
theorem wpOfferedPtlcTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"OfferedPtlc")) (Val #()))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv k.offeredPtlc }} := by
  wp_start_folded as -
  wp_apply (wpOfferedPtlc kv k hk) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.offeredPtlc_matches k))
  iexact Htv

/-- The tree the builder returns is the received PTLC output. -/
theorem wpReceivedPtlcTreeRep (kv : pqscript.CommitKeys) (k : PqChain.Script.CommitKeys) (hk : CommitKeysRep kv k)
    (ev : pqscript.LockValue) (e : LeanScript.Pq.LockValue) (hexp : ev.n'.toNat = e.1) :
    {{ (True : IProp GF) }}
      (App (Val (kv @!! pqscript.CommitKeys.ty @!! go!"ReceivedPtlc")) (Val #ev))
    {{ (tv : pqscript.Tree), RET #tv; TreeRep tv (k.receivedPtlc e) }} := by
  wp_start_folded as -
  wp_apply (wpReceivedPtlc kv k hk ev e hexp) as %tv #Htv
  iapply HΦ
  iapply (treeRep_of_leavesOf tv _ _ _ (_root_.PqGoose.Script.receivedPtlc_matches k e))
  iexact Htv

end

end PqGoose
end Perennial
