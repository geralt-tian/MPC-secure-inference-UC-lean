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
