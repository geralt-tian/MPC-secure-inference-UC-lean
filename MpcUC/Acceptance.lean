import MpcUC.Services

/-!
Acceptance for the two case studies in the static passive model.
The original and OT-expanded services share exactly the same ideal targets.
-/
set_option autoImplicit false
namespace Study.Mixed
open PortUC

def spec := SEAF.spec.route GEO.spec

def expanded (p : Bool) := route (SEAF.OT.service p) (GEO.OT.service p)

theorem baseline : Certified spec real := SEAF.base.route GEO.base

theorem accepted : Certified spec expanded := SEAF.OT.accepted.route GEO.OT.accepted

/-- Replace only the SEAF side of the expanded service. -/
theorem swap_seaf (p : Bool) :
    Emulates (expanded p) (route (SEAF.stagedIdeal p) (GEO.OT.service p)) :=
  SEAF.OT.accepted.replaceLeft (GEO.OT.service p) p

/-- Replace only the GEO side of the expanded service. -/
theorem swap_geo (p : Bool) :
    Emulates (expanded p) (route (SEAF.OT.service p) (GEO.stagedIdeal p)) :=
  GEO.OT.accepted.replaceRight (SEAF.OT.service p) p

/-- The original caller specification is retained even when both second
subcalls are expanded. A single simulator covers all callers and clients. -/
theorem contextual (p : Bool) : Substitutable (expanded p) (ideal p) :=
  accepted.substitute p

/-- A backend with a different transcript still produces the same law on
the pair of outputs. Equality of transcripts between backends is not claimed. -/
theorem unchanged_outputs (p : Bool) : SameOutput (expanded p) (real p) :=
  (accepted.refines p).sameOutput.trans (baseline.refines p).sameOutput.symm

/-- The extension rule is checked for all new request, output and view types.
A fresh certificate suffices. No SEAF or GEO proof is repeated. -/
theorem extend {Q O I J E T : Type} {s : Spec Q O I J} {P : Bool → Port Q O E T}
    (h : Certified s P) (p : Bool) :
    Substitutable (route (expanded p) (P p)) (route (ideal p) (s.ideal p)) :=
  (accepted.route h).substitute p

/-- This theorem pins the actual backends, the target and the arithmetic
postcondition to prevent an accidental drift to a weaker specification. -/
theorem acceptance :
    Certified SEAF.spec SEAF.OT.service ∧ Certified GEO.spec GEO.OT.service ∧
    (∀ p, Correct (expanded p) (routedPost SEAF.post GEO.post)) ∧
    (∀ p, Substitutable (expanded p) (ideal p)) ∧
    (∀ p p', SameOutput (expanded p) (expanded p')) :=
  ⟨SEAF.OT.accepted, GEO.OT.accepted, accepted.correct, contextual, accepted.stable⟩

end Study.Mixed
