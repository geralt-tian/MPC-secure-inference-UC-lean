import MpcUC.Upstream.Staged
import MpcUC.Upstream.Decoders
import MpcUC.Upstream.Lifting
import CslibFrontier.Crypto.Protocols.UC.MultiSession

/-!
# Staged operator realizations in Frontier

The private ports accept one submission per party. A valid start exposes
one party's early event if that party is corrupted. Finish permits private
polls and releases the corresponding late event. The wrapped port samples
the internal hybrid calls together. Its network cannot schedule individual
calls. The ideal service has the same decoder and disclosure schedule.
-/
set_option autoImplicit false
open Cslib.Crypto.Protocols.UC

namespace PortUC.Bridge.Staged

variable {A B Q E T I J : Type} (decode : A → A → Option Q)
  {spec : Spec Q (B × B) I J} {P : Bool → Port Q (B × B) E T}

/-- The local operator certificate supplies a simulator for the staged server
with zero distinguishing error at every call budget. -/
theorem realizesWithin (c : Certified spec P) :
    RealizesWithin (server decode P).protocol (server decode spec.ideal).functionality
      (compSimPoly 2) (fun _ _ _ => 0) := by
  obtain ⟨D, h⟩ := coupling decode c
  exact h.realizesWithin

theorem realizes (c : Certified spec P) :
    Realizes (server decode P).protocol (server decode spec.ideal).functionality := by
  obtain ⟨D, h⟩ := coupling decode c
  exact h.realizes

/-- Every typed input request has a successful two-submission execution
under the honest schedule. Every supported output satisfies the postcondition. -/
theorem honest_post (i : Inputs A Q) (c : Certified spec P) (p : Bool) (q : Q) :
    (honest i.decode P p (i.localInput false q) (i.localInput true q)).All
      fun z => ∃ o, z = success o ∧ spec.post q o :=
  honest_correct i.decode c p _ _ (i.roundtrip q)

/-- Replace any fixed number of independently addressed copies with the
certified staged server. Only the outer protocol's call bound is required. -/
theorem replace_sessions (c : Certified spec P) {m : Nat} {In Out N R : Type}
    {ρ : MultiHybridProtocol m 2 In Out N R (Cmd A) B} {b : Polynomial Nat}
    (budget : ρ.PolyBounded b) :
    Cslib.Crypto.Protocols.UC.Emulates (composeMulti ρ (server decode P).protocol)
      (composeMulti ρ (server decode spec.ideal).functionality.toProtocol) :=
  Realizes.composeMulti budget (server decode P).protocol_bounded
    (server decode spec.ideal).functionality_bounded (realizes decode c)

/-- Each session may use a different word width, request domain, output
type and leakage schedule. Every valid request must be reachable. -/
structure Operator where
  A : Type
  B : Type
  Q : Type
  E : Type
  T : Type
  I : Type
  J : Type
  inputs : Inputs A Q
  spec : Spec Q (B × B) I J
  service : Bool → Port Q (B × B) E T
  certified : Certified spec service

def bundle (i : Inputs A Q) (c : Certified spec P) : Operator :=
  ⟨A,B,Q,E,T,I,J,i,spec,P,c⟩

namespace Operator
variable (o : Operator)

noncomputable def protocol : Protocol 2 (Cmd o.A) o.B Net (Reply o.E o.T) :=
  (server o.inputs.decode o.service).protocol

noncomputable def ideal : IdealFunctionality 2 (Cmd o.A) o.B Net (Reply o.I o.J) :=
  (server o.inputs.decode o.spec.ideal).functionality

theorem realization : Realizes o.protocol o.ideal :=
  realizes o.inputs.decode o.certified

theorem correct (p : Bool) (q : o.Q) :
    (honest o.inputs.decode o.service p (o.inputs.localInput false q)
      (o.inputs.localInput true q)).All fun z => ∃ v, z = success v ∧ o.spec.post q v :=
  honest_post o.inputs o.certified p q

variable {m : Nat} (ops : Fin m → Operator) {In Out N R : Type}
  {ρ : HetMultiHybridProtocol m 2 In Out N R (fun j => Cmd (ops j).A) (fun j => (ops j).B)}
  {b : Polynomial Nat}

/-- Joint emulation for any bounded caller with these heterogeneous private
interfaces. The number and types of sessions are fixed in advance. -/
theorem replace (budget : ρ.PolyBounded b) :
    Cslib.Crypto.Protocols.UC.Emulates (composeHetFamily ρ fun j => (ops j).protocol)
      (composeHetFamily ρ fun j => (ops j).ideal.toProtocol) :=
  Realizes.composeHetFamily (pπ := fun _ => 1) (pF := fun _ => 1) budget
    (fun j => (server (ops j).inputs.decode (ops j).service).protocol_bounded)
    (fun j => (server (ops j).inputs.decode (ops j).spec.ideal).functionality_bounded)
    (fun j => (ops j).realization)

/-- A caller with a proof in the heterogeneous ideal hybrid can link all
the staged implementations without constructing a new joint simulator. -/
theorem compose {G H : Type} {goal : IdealFunctionality 2 In Out G H}
    (budget : ρ.PolyBounded b)
    (outer : Realizes (composeHetFamily ρ fun j => (ops j).ideal.toProtocol) goal) :
    Realizes (composeHetFamily ρ fun j => (ops j).protocol) goal :=
  (replace ops budget).trans outer

end Operator
end PortUC.Bridge.Staged

namespace Study
open PortUC PortUC.Bridge
open PortUC.Bridge.Staged (server realizes)

namespace SEAF.Staged
open Intervals Selectors Precision

theorem alg1 {k h : Nat} (w : Window k h) :
    Realizes (server pair (singlePort w)).protocol
      (server pair (singleSpec w).ideal).functionality :=
  realizes pair (alg1_accepted w)

/-- Ideal comparison/equality followed by two ideal binary OTs. -/
theorem alg2 :
    Realizes (server Request.decode OT.service).protocol
      (server Request.decode spec.ideal).functionality :=
  realizes Request.decode OT.accepted

theorem alg3 (k h : Nat) :
    Realizes (server pair (alg3_expanded k h)).protocol
      (server pair (pairSpec k h).ideal).functionality :=
  realizes pair (alg3_expanded_accepted k h)

theorem alg4 (k h : Nat) :
    Realizes (server pair (alg4_expanded k h)).protocol
      (server pair (tripleSpec k h).ideal).functionality :=
  realizes pair (alg4_expanded_accepted k h)

variable {g : Grid} {c : Config} (a : Affine.Params g c)

/-- The ideal AppTR noise law is an explicit parameter of the service. -/
theorem alg5 :
    Realizes (server pair (Affine.service a)).protocol
      (server pair (Affine.spec a).ideal).functionality :=
  realizes pair (Affine.accepted a)

/-- The combined selectors fix the public rounding increment. -/
theorem alg6 (b : Bool) :
    Realizes (server pair (Combined.service6 a b)).protocol
      (server pair (selectorSpec (target6 g.h (Combined.core a b))).ideal).functionality :=
  realizes pair (Combined.accepted6 a b)

theorem alg7 (b odd fold : Bool) :
    Realizes (server pair (Combined.service7 a b odd fold)).protocol
      (server pair (selectorSpec (target7 g.h odd fold (Combined.core a b))).ideal).functionality :=
  realizes pair (Combined.accepted7 a b odd fold)

end SEAF.Staged

namespace GEO.Staged

theorem alg1 :
    Realizes (server Request.decode Algorithm1.service).protocol
      (server Request.decode spec.ideal).functionality :=
  realizes Request.decode Algorithm1.accepted

theorem alg2 :
    Realizes (server Lift.Wide.decode Lift.service).protocol
      (server Lift.Wide.decode Lift.spec.ideal).functionality :=
  realizes Lift.Wide.decode Lift.accepted

theorem alg3 (w k : Nat) :
    Realizes (server (Division.Request.decode w k) (Division.service w k)).protocol
      (server (Division.Request.decode w k) (Division.spec w k).ideal).functionality :=
  realizes (Division.Request.decode w k) (Division.accepted w k)

variable {μ f d l n : Nat}

/-- Exact truncation of the reconstructed row, with public encoded factors. -/
theorem alg4 (a : Tables.Exp.Params μ f d l) :
    Realizes (server pair (Shared.real (Tables.Exp.program a))).protocol
      (server pair (Shared.spec (Tables.Exp.program a)).ideal).functionality :=
  realizes pair (Tables.Exp.accepted a)

theorem alg5 (a : RangeExp.Params l f) :
    Realizes (server (RangeExp.Request.decode l f) (RangeExp.service a)).protocol
      (server (RangeExp.Request.decode l f) (RangeExp.spec a).ideal).functionality :=
  realizes (RangeExp.Request.decode l f) (RangeExp.accepted a)

/-- Exact truncation followed by sign extension. -/
theorem alg6 (a : Tables.Sin.Params n d l) :
    Realizes (server pair (Shared.real (Tables.Sin.program a))).protocol
      (server pair (Shared.spec (Tables.Sin.program a)).ideal).functionality :=
  realizes pair (Tables.Sin.accepted a)

end GEO.Staged

namespace Papers
open PortUC.Bridge.Staged (Operator bundle Cmd)

/-- Session zero computes SEAF flags. Session one computes GEO MW. -/
def staged : Fin 2 → Operator :=
  Fin.cases (bundle SEAF.Request.inputs SEAF.OT.accepted)
    (fun _ => bundle GEO.Request.inputs GEO.Algorithm1.accepted)

/-- Link the two implementations into any verified two-party caller. -/
theorem staged_compose {In Out N R G H : Type}
    {ρ : HetMultiHybridProtocol 2 2 In Out N R
      (fun j => Cmd (staged j).A) (fun j => (staged j).B)}
    {goal : IdealFunctionality 2 In Out G H} {b : Polynomial Nat}
    (budget : ρ.PolyBounded b)
    (outer : Realizes (composeHetFamily ρ fun j => (staged j).ideal.toProtocol) goal) :
    Realizes (composeHetFamily ρ fun j => (staged j).protocol) goal :=
  Operator.compose staged budget outer

end Papers
end Study
