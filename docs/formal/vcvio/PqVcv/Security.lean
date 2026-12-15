import PqVcv.P521
import PqVcv.Shrincs.Stateful
import PqVcv.Shrincs.Ledger
import PqVcv.Shrincs.Stateless
import PqVcv.Shrincs.Binding
import PqVcv.Channel.TapTree
import PqVcv.Channel.Game
import PqVcv.Channel.Instances
import PqVcv.Channel.Shrincs
import PqVcv.Channel.Keys
import PqVcv.Channel.Derived
import PqVcv.Channel.Revocation

/-!
# The axiom audit

Every theorem the documentation cites is checked here to depend on no axiom
beyond Lean's three standard ones (`propext`, `Classical.choice`,
`Quot.sound`). A `sorry` anywhere beneath one of them, in this package or in
VCVio or libp521, shows up as `sorryAx` and fails the build, and so does a
`native_decide`, whose compiled evaluation is an axiom of its own.
-/

open Lean Elab Command in
run_cmd do
  for name in [
      ``PqVcv.P521.channel_euf_cma,
      ``PqVcv.P521.loss_le,
      ``PqVcv.P521.two_pow_520_le_n,
      ``PqVcv.Shrincs.fxmss_bound,
      ``PqVcv.Shrincs.wotsC_bound,
      ``PqVcv.Shrincs.wotsC_coefficients,
      ``PqVcv.Shrincs.encoding_noMaximumOutput,
      ``PqVcv.Shrincs.epochToTweak_injective,
      ``PqVcv.Shrincs.chainTweak_injective,
      ``PqVcv.Shrincs.treeTweak_injective,
      ``PqVcv.Shrincs.chain_ne_tree,
      ``PqVcv.Shrincs.Ledger.history_of_noReuse,
      ``PqVcv.Shrincs.Ledger.replay_apply,
      ``PqVcv.Shrincs.Ledger.firstAt_of_noReuse,
      ``PqVcv.Shrincs.Ledger.noReuse_reverse,
      ``PqVcv.Shrincs.Ledger.replay_reuse,
      ``PqVcv.Shrincs.Stateless.stateless_bound,
      ``PqVcv.Shrincs.Stateless.rawParams_valid,
      ``PqVcv.Shrincs.Stateless.addressBounds,
      ``PqVcv.Shrincs.Stateless.len_eq,
      ``PqVcv.Shrincs.Binding.verify_cases,
      ``PqVcv.Shrincs.Binding.statelessMsg_injective,
      ``PqVcv.Shrincs.Binding.statefulMsg_injective,
      ``PqVcv.Shrincs.Binding.contextPrefix_append_injective,
      ``PqVcv.Shrincs.Binding.stateless_fresh_of_root_ne,
      ``PqVcv.Shrincs.Binding.stateful_fresh_of_root_ne,
      ``PqVcv.Channel.leafInput_injective,
      ``PqVcv.Channel.compactSize_append_injective,
      ``PqVcv.Channel.branchInput_eq,
      ``PqVcv.Channel.tag_collision_of_leafInput_eq_branchInput,
      ``PqVcv.Channel.mem_paths_of_extract_eq_none,
      ``PqVcv.Channel.collision_of_extract_eq_some,
      ``PqVcv.Channel.mem_leaves_or_collision,
      ``PqVcv.Channel.wins_imp,
      ``PqVcv.Channel.channel_reduction,
      ``PqVcv.Channel.signHashQueryBound_reduction,
      ``PqVcv.Channel.channel_ecc,
      ``PqVcv.Channel.channel_pq,
      ``PqVcv.Channel.Commute.run_comm,
      ``PqVcv.Channel.TwoPath.channel_reduction_two,
      ``PqVcv.Channel.TwoPath.keygenCouple_of_swap,
      ``PqVcv.Channel.RomSync.strongUnforgeableAdvantage_romSim,
      ``PqVcv.Channel.RomSync.signingQueryBound_romSim,
      ``PqVcv.Channel.Shrincs.keygenSwap_rom,
      ``PqVcv.Channel.Shrincs.keygenCouple_shared,
      ``PqVcv.Channel.Shrincs.fxmss_le,
      ``PqVcv.Channel.Shrincs.romQueryBound_reductionX,
      ``PqVcv.Channel.Shrincs.signingQueryBound_reductionY,
      ``PqVcv.Channel.Shrincs.channel_shrincs,
      ``PqVcv.Channel.Keys.run_embed,
      ``PqVcv.Channel.Keys.wasQueried_proj,
      ``PqVcv.Channel.Keys.experiment_embed,
      ``PqVcv.Channel.Keys.unforgeableAdvantage_power_le,
      ``PqVcv.Channel.Keys.channel_power,
      ``PqVcv.Channel.Keys.rom_swap,
      ``PqVcv.Channel.Keys.rom_drop,
      ``PqVcv.Channel.Keys.sampleAll_resample,
      ``PqVcv.Channel.Keys.resample_rom,
      ``PqVcv.Channel.Derived.resample_ecc,
      ``PqVcv.Channel.Derived.resample_pq,
      ``PqVcv.Channel.Derived.tweakLaws_normalized,
      ``PqVcv.Channel.Derived.tweakLaws_p521,
      ``PqVcv.Channel.Derived.sign_step,
      ``PqVcv.Channel.Derived.run_untweak,
      ``PqVcv.Channel.Derived.advantage_untweak,
      ``PqVcv.Channel.Derived.signHashQueryBound_untweak,
      ``PqVcv.Channel.Derived.runtime_eq_rom,
      ``PqVcv.Channel.Derived.advantage_untweak_ecc,
      ``PqVcv.Channel.Derived.channel_derived,
      ``PqVcv.Channel.Derived.channel_power_derived,
      ``PqVcv.Channel.Revocation.relabel_step,
      ``PqVcv.Channel.Revocation.relabQ_hit,
      ``PqVcv.Channel.Revocation.relabQ_step,
      ``PqVcv.Channel.Revocation.query_eq_relabQ,
      ``PqVcv.Channel.Revocation.randomOracle_caches,
      ``PqVcv.Channel.Revocation.sign_step,
      ``PqVcv.Channel.Revocation.run_unaffine,
      ``PqVcv.Channel.Revocation.randomOracle_hit,
      ``PqVcv.Channel.Revocation.verify_step,
      ``PqVcv.Channel.Revocation.advantage_unaffine,
      ``PqVcv.Channel.Revocation.relabel_lift_eq,
      ``PqVcv.Channel.Revocation.relabQ_bound,
      ``PqVcv.Channel.Revocation.signHashQueryBound_unaffine,
      ``PqVcv.Channel.Revocation.affineLaws_normalized,
      ``PqVcv.Channel.Revocation.affineLaws_p521,
      ``PqVcv.Channel.Revocation.advantage_unaffine_ecc,
      ``PqVcv.Channel.Revocation.channel_revocation] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms: {extra}"
