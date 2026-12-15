import MpcUC.Execution
import MpcUC.Tables

/-!
Refinement preserves the distribution of the caller's output.
Every leaf of a finite fair-coin tree has positive probability, so a
postcondition that holds on all ideal leaves holds on all real leaves.
-/
set_option autoImplicit false
namespace PortUC

variable {α β Q O E T I J V W : Type}

/-- A predicate holds on every possible outcome of a draw. -/
def Draw.All (d : Draw α) (P : α → Prop) : Prop :=
  match d with
  | .pure x => P x
  | .coin l r => l.All P ∧ r.All P

@[simp] theorem Draw.all_bind (d : Draw α) (k : α → Draw β) (P : β → Prop) :
    (d.bind k).All P ↔ d.All (fun x => (k x).All P) := by
  induction d <;> simp [Draw.bind, Draw.All, *]

/-- The postcondition concerns caller outputs for each admissible request. -/
def Correct (P : Port Q O E T) (post : Q → O → Prop) : Prop :=
  ∀ q, (P q).All (fun x => post q x.1)

/-- Equality of the output marginals, allowing different observation types. -/
def SameOutput (P : Port Q O E T) (F : Port Q O I J) : Prop :=
  ∀ (q : Q) (f : O → Rat),
    (P q).expect (fun x => f x.1) = (F q).expect (fun x => f x.1)

variable {P : Port Q O E T} {F : Port Q O I J} {G : Port Q O V W}
  {post : Q → O → Prop}

theorem SameOutput.symm (h : SameOutput P F) : SameOutput F P :=
  fun q f => (h q f).symm

theorem SameOutput.trans (h : SameOutput P F) (h' : SameOutput F G) : SameOutput P G :=
  fun q f => (h q f).trans (h' q f)

/-- Project an activation onto its pending output, ignoring all observer state. -/
theorem Refines.sameOutput (h : Refines P F) : SameOutput P F := by
  let silent : Observer E T Unit Unit Unit :=
    ⟨.pure (), fun _ _ => .pure ((), ()), fun _ _ _ => .pure ((), fun _ _ => .pure ())⟩
  obtain ⟨S, _, _, step⟩ := h Unit Unit Unit silent
  intro q f
  let score : Unit × Slot O Unit → Rat := fun z =>
    match z.2 with
    | .pending o _ => f o
    | _ => 0
  simpa only [activate, Draw.expect_bind, Draw.expect, score, Draw.expect_const]
    using step () 0 q score

private theorem failure (d : Draw α) (p : α → Prop) [DecidablePred p] :
    let mass := d.expect (fun a => if p a then 0 else 1)
    0 ≤ mass ∧ (mass = 0 ↔ d.All p) := by
  induction d with
  | pure a =>
    by_cases ha : p a <;> simp [Draw.expect, Draw.All, ha] <;> decide
  | coin l r hl hr =>
    simp only [Draw.expect, Draw.All]
    grind

theorem SameOutput.correct (h : SameOutput P F) (hc : Correct F post) : Correct P post := by
  classical
  intro q
  apply (failure (P q) (fun x => post q x.1)).2.mp
  rw [h q (fun o => if post q o then 0 else 1)]
  exact (failure (F q) (fun x => post q x.1)).2.mpr (hc q)

theorem Refines.correct (h : Refines P F) (hc : Correct F post) : Correct P post :=
  h.sameOutput.correct hc

end PortUC
