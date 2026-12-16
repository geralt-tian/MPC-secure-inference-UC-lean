import MpcUC
import Lean

/-!
Check every imported project declaration, including helper definitions and
generated declarations. Dependencies of declarations are followed transitively.
Require that the top-level import includes every source module on disk.
-/
open Lean

run_cmd do
  let env ← getEnv
  let sources ← System.FilePath.walkDir "MpcUC"
  let mut files : Nat := 1
  for path in sources do
    if path.extension == some "lean" then
      let modName := (String.intercalate "." (path.withExtension "").components).toName
      unless (env.getModuleIdx? modName).isSome do
        throwError m!"MpcUC.lean does not import {modName}"
      files := files + 1
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`MpcUC).isPrefixOf mod do continue
    modules := modules + 1
    for ci in data.constants do
      declarations := declarations + 1
      if ci.isTheorem then thms := thms + 1
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          throwError m!"{ci.name} depends on unapproved axiom {ax}"
        unless used.contains ax do used := used.push ax
  unless files == modules && thms != 0 do
    throwError m!"Incomplete audit ({files} source modules, {modules} loaded, {thms} theorems)"
  logInfo m!"Checked {modules} project modules and {declarations} declarations ({thms} theorem constants including generated helpers)."
  logInfo m!"Transitive axioms: {used}"

/- Make the main interfaces and negative tests mandatory, even after a refactor. -/
#print axioms PortUC.Bridge.Staged.Contract.honest
#print axioms PortUC.Bridge.Staged.Contract.certify
#print axioms PortUC.Bridge.Staged.Contract.early_eq
#print axioms PortUC.Draw.difference_sound
#print axioms PortUC.Bridge.Staged.Contract.matches_iff
#print axioms Examples.PrivateAnd.honest
#print axioms Examples.PrivateAnd.secure
#print axioms Examples.PrivateAnd.swapped_incorrect
#print axioms Examples.PrivateAnd.fixed_rejected
#print axioms Examples.PrivateAnd.broadcast_rejected
#print axioms Examples.PrivateAnd.bad_plan_rejected
#print axioms Examples.PrivateAnd.probabilities
#print axioms Examples.PrivateAnd.checked_joint
#print axioms Study.Papers.posterior
#print axioms Study.Papers.extend
#print axioms Study.Papers.messages
#print axioms Study.Papers.downstream
#print axioms Study.SEAF.Upstream.seaf_joint
#print axioms Study.GEO.Lift.Upstream.replace_ot_sfe
#print axioms Study.GEO.Lift.Upstream.honest_correct
#print axioms Study.GEO.Analytic.endpoint_tapes
#print axioms PortUC.Rejection.leaky_not_certified
#print axioms PortUC.Rejection.fixedFalse_not_certified
#print axioms Study.SEAF.Timing.cannot_delay_both
#print axioms Study.GEO.Shift.Timing.cannot_delay_error
#print axioms Study.Upstream.GMW.fresh
#print axioms Study.Upstream.GMW.Secure.compose
#print axioms Study.Examples.Relu.secure
#print axioms Study.Examples.Relu.unsigned_rejected
#print axioms Study.SEAF.Circuit.fitted6_error
#print axioms Study.SEAF.Circuit.fitted7_error
#print axioms Study.GEO.Circuit.alg5_ulp
#print axioms Study.GEO.Circuit.alg4_shift
#print axioms Study.GEO.Circuit.alg5_table
#print axioms Study.GEO.Circuit.alg6_shift
#print axioms Study.GEO.Analytic.endpoint_micro_ulp
#print axioms Study.GEO.Analytic.range_tapes_ulp
#print axioms Study.SEAF.Circuit.alg1
#print axioms Study.SEAF.Circuit.alg2
#print axioms Study.SEAF.Circuit.alg3
#print axioms Study.SEAF.Circuit.alg4
#print axioms Study.SEAF.Circuit.alg5
#print axioms Study.SEAF.Circuit.alg6
#print axioms Study.SEAF.Circuit.alg7
#print axioms Study.GEO.Circuit.alg1
#print axioms Study.GEO.Circuit.alg2
#print axioms Study.GEO.Circuit.alg3
#print axioms Study.GEO.Circuit.alg4
#print axioms Study.GEO.Circuit.alg5
#print axioms Study.GEO.Circuit.alg6
#print axioms Study.GEO.Circuit.alg4_ulp
#print axioms Study.GEO.Circuit.alg4_shift_ulp
#print axioms Study.GEO.Circuit.alg5_table_ulp
#print axioms Study.GEO.Circuit.alg6_ulp
#print axioms Study.GEO.Circuit.alg6_shift_ulp

/- Staged servers, their operational laws and separation results. -/
#print axioms PortUC.Draw.sample_eval
#print axioms PortUC.Refines.extract_staged
#print axioms PortUC.Bridge.Coupling.exec_eq
#print axioms PortUC.Bridge.Coupling.realizesWithin
#print axioms PortUC.Bridge.Staged.realizesWithin
#print axioms PortUC.Bridge.Staged.Operator.compose
#print axioms PortUC.Bridge.Staged.replace_sessions
#print axioms PortUC.Bridge.Staged.hidden_step
#print axioms PortUC.Bridge.Staged.private_polls_stable
#print axioms PortUC.Bridge.Staged.run_honest
#print axioms PortUC.Bridge.Staged.Operator.run_correct
#print axioms PortUC.Bridge.Staged.returns_exists
#print axioms PortUC.Bridge.Staged.Returns.post
#print axioms Study.Papers.staged_compose
#print axioms Study.GEO.Lift.Upstream.recorded_simulation
#print axioms Study.GEO.Lift.Upstream.RawGate.timing_advantage
#print axioms Study.GEO.Lift.Upstream.RawGate.not_realizes_fsfe
#print axioms Study.GEO.Lift.Upstream.Comparison.certified_alignment
#print axioms Study.GEO.Lift.Upstream.Comparison.receiver_recorded
#print axioms Study.GEO.Lift.Upstream.Comparison.sender_timing
#print axioms Study.GEO.ShiftPrivacy.alg4_iff
#print axioms Study.GEO.ShiftPrivacy.alg6_iff
#print axioms Study.GEO.ShiftPrivacy.exp_zero
#print axioms Study.GEO.ShiftPrivacy.sin_zero
#print axioms Study.GEO.ShiftLeak.leakage_pmf
#print axioms Study.GEO.ShiftLeak.alg4_full
#print axioms Study.GEO.ShiftLeak.alg6_terms
#print axioms Study.SEAF.Staged.alg1
#print axioms Study.SEAF.Staged.alg2
#print axioms Study.SEAF.Staged.alg3
#print axioms Study.SEAF.Staged.alg4
#print axioms Study.SEAF.Staged.alg5
#print axioms Study.SEAF.Staged.alg6
#print axioms Study.SEAF.Staged.alg7
#print axioms Study.SEAF.Staged.run1
#print axioms Study.SEAF.Staged.run2
#print axioms Study.SEAF.Staged.run3
#print axioms Study.SEAF.Staged.run4
#print axioms Study.SEAF.Staged.run5
#print axioms Study.SEAF.Staged.run6
#print axioms Study.SEAF.Staged.run7
#print axioms Study.GEO.Staged.alg1
#print axioms Study.GEO.Staged.alg2
#print axioms Study.GEO.Staged.alg3
#print axioms Study.GEO.Staged.alg4
#print axioms Study.GEO.Staged.alg5
#print axioms Study.GEO.Staged.alg6
#print axioms Study.GEO.Staged.run1
#print axioms Study.GEO.Staged.run2
#print axioms Study.GEO.Staged.run3
#print axioms Study.SEAF.Staged.run5_law
#print axioms Study.SEAF.Staged.fitted5_error
#print axioms Study.SEAF.Staged.fitted6_error
#print axioms Study.SEAF.Staged.fitted7_error
#print axioms Study.GEO.Staged.alg4_shift
#print axioms Study.GEO.Staged.alg6_shift
#print axioms Study.GEO.Staged.alg4_ulp
#print axioms Study.GEO.Staged.alg4_shift_ulp
#print axioms Study.GEO.Staged.alg5_ulp
#print axioms Study.GEO.Staged.alg6_ulp
#print axioms Study.GEO.Staged.alg6_shift_ulp

#print axioms PortUC.Bridge.Staged.Sequential.joint
#print axioms PortUC.Bridge.Staged.Sequential.boundary_certified
#print axioms CrypTen.affine_eq
#print axioms CrypTen.Local.secure
#print axioms CrypTen.Beaver.reconstruct
#print axioms CrypTen.Beaver.secure
#print axioms CrypTen.Beaver.Timing.early_rejected
#print axioms CrypTen.Square.secure
#print axioms CrypTen.Bilinear.Map.joint
#print axioms CrypTen.Bilinear.dot_correct
#print axioms CrypTen.Bilinear.dot_secure
#print axioms CrypTen.Bilinear.matmul_correct
#print axioms CrypTen.Bilinear.matmul_secure
#print axioms CrypTen.Convolution.conv1d_secure
#print axioms CrypTen.Convolution.conv2d_secure
#print axioms CrypTen.Binary.secure
#print axioms CrypTen.SPK.add_eq
#print axioms CrypTen.SPKShares.reconstruct
#print axioms CrypTen.SPKBeaver.count
#print axioms CrypTen.SPKBeaver.gate_law
#print axioms CrypTen.SPKBeaver.secure
#print axioms CrypTen.B2A.reconstruct
#print axioms CrypTen.B2A.secure
#print axioms CrypTen.LTZ.secure
#print axioms CrypTen.lt_secure
#print axioms CrypTen.Compare.signed
#print axioms CrypTen.Logic.min_counterexample
#print axioms CrypTen.Activation.strict_signed
#print axioms CrypTen.relu_secure
#print axioms CrypTen.Activation.relu_decoded
#print axioms CrypTen.abs_secure
#print axioms CrypTen.Activation.abs_signed
#print axioms CrypTen.Wrap.reconstruct_nat
#print axioms CrypTen.Wrap.secure
#print axioms CrypTen.Wrap.skip_probability
#print axioms CrypTen.Rescale.secure
#print axioms CrypTen.Rescale.no_plain_certificate
#print axioms CrypTen.Rescale.wrap_sign_flip
#print axioms CrypTen.SignedWrap.probability
#print axioms CrypTen.Layer.honest
#print axioms CrypTen.Layer.secure
#print axioms CrypTen.Layer.signed
#print axioms CrypTen.Layer.Scaled.secure
#print axioms CrypTen.Layer.Scaled.honest
#print axioms CrypTen.Layer.Scaled.error
#print axioms CrypTen.Layer.Scaled.distribution
#print axioms CrypTen.Layer.Scaled.error_probability
#print axioms CrypTen.Bilinear.ger_correct
#print axioms CrypTen.Bilinear.ger_secure
#print axioms CrypTen.Reduction.sum_honest
#print axioms CrypTen.Reduction.sum_secure
#print axioms CrypTen.Reduction.cumsum_honest
#print axioms CrypTen.Reduction.cumsum_secure
#print axioms CrypTen.Reduction.trace_honest
#print axioms CrypTen.Reduction.trace_secure
#print axioms CrypTen.Layout.honest
#print axioms CrypTen.Layout.secure
#print axioms CrypTen.Layout.repeated
#print axioms CrypTen.Mux.select
#print axioms CrypTen.Mux.secure
#print axioms CrypTen.Extremum.signed
#print axioms CrypTen.Extremum.secure

#print axioms PortUC.Bridge.Staged.Parallel.joint
#print axioms PortUC.Bridge.Staged.Parallel.marginal
#print axioms PortUC.Bridge.Staged.WordGate.weighted
#print axioms PortUC.Bridge.Staged.WordGate.joint
#print axioms CrypTen.LocalBinary.correct
#print axioms CrypTen.LocalBinary.xor_secure
#print axioms CrypTen.LocalBinary.secure
#print axioms CrypTen.LocalBinary.no_refresh
#print axioms CrypTen.Scatter.injective_write
#print axioms CrypTen.Scatter.winner_agreement
#print axioms CrypTen.Scatter.honest
#print axioms CrypTen.Scatter.secure
#print axioms CrypTen.WordB2A.reconstruct
#print axioms CrypTen.WordB2A.doubled
#print axioms CrypTen.WordB2A.joint
#print axioms CrypTen.WordB2A.honest
#print axioms CrypTen.WordB2A.secure
#print axioms CrypTen.RoundTrip.Additive.secure
#print axioms CrypTen.RoundTrip.Additive.intermediate
#print axioms CrypTen.RoundTrip.Xor.secure
#print axioms CrypTen.RoundTrip.Xor.intermediate
#print axioms CrypTen.Relations.signed_iff
#print axioms CrypTen.Relations.pair_failure
#print axioms CrypTen.Relations.secure
#print axioms CrypTen.TotalOrder.lt_correct
#print axioms CrypTen.TotalOrder.honest
#print axioms CrypTen.TotalOrder.secure
#print axioms CrypTen.TotalEquality.agreement_iff
#print axioms CrypTen.TotalEquality.signed
#print axioms CrypTen.TotalEquality.secure
#print axioms CrypTen.Sign.parity
#print axioms CrypTen.Sign.distribution
#print axioms CrypTen.Sign.strict_signed
#print axioms CrypTen.Sign.total_signed
#print axioms CrypTen.Sign.secure
#print axioms CrypTen.Sign.fresh_rejected
#print axioms CrypTen.Sign.Refreshed.secure
#print axioms CrypTen.Sign.Refreshed.total_signed
#print axioms CrypTen.TotalExtremum.signed
#print axioms CrypTen.TotalExtremum.secure
#print axioms CrypTen.Clamp.decoded
#print axioms CrypTen.Clamp.secure
#print axioms CrypTen.Clamp.relu6_secure
#print axioms CrypTen.Clamp.relu6_decoded
#print axioms CrypTen.Clamp.hardtanh_secure
#print axioms CrypTen.Clamp.hardtanh_decoded
#print axioms CrypTen.ViaBinary.secure
#print axioms CrypTen.ViaBinary.floor
#print axioms CrypTen.ViaBinary.wrap_example
#print axioms CrypTen.FixedProduct.signed
#print axioms CrypTen.FixedProduct.secure
#print axioms CrypTen.FixedProduct.error
#print axioms CrypTen.Layer.Floor.secure
#print axioms CrypTen.Layer.Floor.signed
#print axioms CrypTen.Layer.Floor.error

#print axioms CrypTen.FixedProduct.decoded
#print axioms CrypTen.Layer.Floor.decoded
#print axioms CrypTen.Product.singleton
#print axioms CrypTen.Product.nonsingleton
#print axioms CrypTen.Product.honest
#print axioms CrypTen.Product.secure
#print axioms CrypTen.Product.raw_honest
#print axioms CrypTen.Product.raw_secure
#print axioms CrypTen.Product.fixed_honest
#print axioms CrypTen.Product.fixed_secure
#print axioms CrypTen.Product.order_witness
#print axioms CrypTen.Extrema.max_signed
#print axioms CrypTen.Extrema.min_signed
#print axioms CrypTen.Extrema.secure
