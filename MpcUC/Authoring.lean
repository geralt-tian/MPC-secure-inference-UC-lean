import MpcUC.Upstream.Returns

/-!
# Writing a two-party operator

The standard contract discloses just the selected party's own submission at
start and its own output at finish, in addition to the staged server's public
control flow. The protocol author chooses the *whole* output distribution.
For a different disclosure policy use `PortUC.Spec` directly.

Correctness of an honest run can be established before attempting simulation.
A simulator must generate an early event using only the local submission. It
saves a continuation which takes the local output only on delivery.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged

/-- A is a single submission, Q a decoded request, B a single output.
The ideal sampler and the postcondition are independent of the real program. -/
structure Contract (A Q B : Type) where
  inputs : Inputs A Q
  sample : Q → Draw (B × B)
  post : Q → B × B → Prop
  sound : ∀ q, (sample q).All (post q)

namespace Contract
variable {A Q B E T : Type} (c : Contract A Q B)
  {P : Bool → Port Q (B × B) E T}

def own (p : Bool) (o : B × B) : B := if p then o.2 else o.1

/-- Only the local submission and the corresponding output are passed to
the simulator. Review what these two projections themselves encode. -/
def spec : Spec Q (B × B) A B :=
  Spec.ofShares c.sample c.post c.sound c.inputs.localInput own (fun _ x y => (x,y))

/-- A complete honest run has a result and every such result is correct.
This uses the real program's arithmetic proof alone, even for a leaky program. -/
theorem honest (ok : ∀ p, Correct (P p) c.post) (κ : Nat) (p : Bool) (q : Q) :
    (∃ o, Returns c.inputs P κ p q o) ∧
    (∀ o, Returns c.inputs P κ p q o → c.post q o) := by
  have runs (o : B × B) : Returns c.inputs P κ p q o ↔
      ∃ z ∈ (P p q).pmf.support, o = z.1 := by
    unfold Returns
    rw [run_honest, honest_trace _ P _ _ _ (c.inputs.roundtrip q), Draw.pmf_bind,
      PMF.mem_support_bind_iff]
    simp [Draw.pmf, success, Prod.ext_iff]
  constructor
  · obtain ⟨z,hz⟩ := (P p q).pmf.support_nonempty
    exact ⟨z.1, (runs _).mpr ⟨z,hz,rfl⟩⟩
  · intro o ho
    obtain ⟨z,hz,rfl⟩ := (runs o).mp ho
    exact (ok p q).of_support hz

/-- One joint distribution test for both parties. The output pair and the
two events are tested together. The plan is fixed before choosing a request. -/
def Matches (P : Bool → Port Q (B × B) E T)
    (plan : Bool → A → Draw (E × (B → T))) : Prop :=
  ∀ (p : Bool) (q : Q) (f : (B × B) × E × T → Rat),
    (P p q).expect f = (c.sample q).expect fun o =>
      (plan p (c.inputs.localInput p q)).expect fun v => f (o, v.1, v.2 (own p o))

/-- Convert the author's joint law to the library certificate without an
extra proof that the simulator respects the start/finish boundary. -/
theorem certify {plan : Bool → A → Draw (E × (B → T))}
    (h : c.Matches P plan) : Certified c.spec P := by
  refine ⟨fun p _ _ _ obs => ⟨stagedSimulator obs (plan p), rfl, rfl, ?_⟩⟩
  intro s i q f
  simp only [activate, spec, Spec.ofShares, stagedSimulator, Draw.expect_bind, Draw.expect]
  exact h p q (fun z => (obs.start s i z.2.1).expect fun a =>
    f (a.1, .pending z.1 fun now => a.2 now z.2.2))

/-- Keep the decoder that defined the local disclosures when packaging the
operator for Frontier realization and composition. -/
def operator (cert : Certified c.spec P) : Operator := bundle c.inputs cert

/-- Diagnostic valid for *any* certificate, even one built without `Matches`.
Two requests with the same local submission must give the same early law.
A single distinguishing test refutes certification for this contract. -/
theorem early_eq (cert : Certified c.spec P) (p : Bool) (q q' : Q)
    (same : c.inputs.localInput p q = c.inputs.localInput p q') (test : E → Rat) :
    (P p q).expect (fun z => test z.2.1) = (P p q').expect (fun z => test z.2.1) := by
  obtain ⟨plan, law⟩ := (cert.refines p).extract_staged
  let score := fun z : (B × B) × Option E × Option T => (z.2.1.map test).getD 0
  have first (x : Q) := law x score
  simp only [spec, Spec.ofShares, score, Draw.expect_bind, Draw.expect,
    Option.map_some, Option.getD_some, Draw.expect_const] at first
  rw [first q, first q', same]

end Contract
end PortUC.Bridge.Staged
