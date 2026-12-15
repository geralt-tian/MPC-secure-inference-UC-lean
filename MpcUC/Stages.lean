import MpcUC.Execution
import MpcUC.Chain
import MpcUC.Tables

/-!
A simulator may need only part of the permitted leakage at activation.
The rest is delivered to its callback from the ideal port at completion.
-/
set_option autoImplicit false
namespace PortUC
variable {Q O C R σ E T V W K I J L L' : Type}

/-- The port itself, rather than the simulator, holds the late field. -/
def delay (F : Port Q O K Unit) (cut : K → I × J) : Port Q O I J :=
  fun q => (F q).bind fun z => .pure (z.1, cut z.2.1)

/-- A causal implementation of the local simulator. It may only use I
to choose the early view and the function that processes J later. -/
def SplitLaw (sim : K → Draw (E × T)) (cut : K → I × J)
    (plan : I → Draw (E × (J → T))) : Prop :=
  ∀ (k : K) (f : E × T → Rat), (sim k).expect f =
    (plan (cut k).1).expect fun v => f (v.1, v.2 (cut k).2)

def stagedSimulator (A : Observer E T C R σ) (plan : I → Draw (E × (J → T))) :
    Observer I J C R σ where
  init := A.init
  talk := A.talk
  start s i e := (plan e).bind fun v =>
    (A.start s i v.1).bind fun a =>
      .pure (a.1, fun now j => a.2 now (v.2 j))

theorem LocalLaw.delay {P : Port Q O E T} {F : Port Q O K Unit}
    {sim : K → Draw (E × T)} {cut : K → I × J} {plan : I → Draw (E × (J → T))}
    (h : LocalLaw P F sim) (hs : SplitLaw sim cut plan) :
    Refines P (PortUC.delay F cut) := by
  intro C R σ A
  refine ⟨stagedSimulator A plan, rfl, rfl, ?_⟩
  intro s i q f
  simp only [activate, PortUC.delay, stagedSimulator, Draw.expect_bind, Draw.expect]
  rw [h q]
  apply Draw.congr
  intro z
  exact hs z.2.1 (fun v => (A.start s i v.1).expect fun a =>
    f (a.1, .pending z.1 fun now => a.2 now v.2))

/-- Pre-sample a private table of responses for a finite late alphabet.
Only the selected response is used. This is an existence proof with no
efficiency bound for large alphabets. -/
def chainPlan [DecidableEq J] (js : List J) (fallback : J)
    (outer : I → Draw (L × (J → L'))) (first : L → Draw (E × T))
    (second : L' → Draw (V × W)) : I → Draw ((E × T) × (J → V × W)) :=
  fun i => (outer i).bind fun x => (first x.1).bind fun a =>
    (tableDraw js (fun j => second (x.2 j)) fallback).bind fun tab => .pure (a, tab)

theorem SplitLaw.chain [DecidableEq J] {sim : K → Draw (L × L')}
    {cut : K → I × J} {plan : I → Draw (L × (J → L'))} (h : SplitLaw sim cut plan)
    (js : List J) (fallback : J) (all : ∀ j, j ∈ js)
    (first : L → Draw (E × T)) (second : L' → Draw (V × W)) :
    SplitLaw (chainSim sim first second) cut (chainPlan js fallback plan first second) := by
  intro k f
  simp only [chainSim, chainPlan, Draw.expect_bind, Draw.expect]
  rw [h k]
  apply Draw.congr
  intro x
  apply Draw.congr
  intro a
  exact (table_marginal js (fun j => second (x.2 j)) fallback (cut k).2
    (all _) (fun b => f (a, b))).symm

end PortUC
