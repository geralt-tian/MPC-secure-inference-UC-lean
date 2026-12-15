import Cslib.Probability.StatisticalDistance
import MpcUC.Uniform
import MpcUC.Operator
import MpcUC.Upstream.Sharing

/-!
Interpret each finite draw using CSLib's uniform Boolean PMF. Equality of
rational tests suffices for equality of PMFs even for infinite alphabets.
The scoped statistical distance only requires finiteness of the output type.
-/

set_option autoImplicit false
namespace PortUC
open Cslib.Probability.PMF

variable {α β Q O E T I J : Type}

noncomputable def Draw.pmf : Draw α → PMF α
  | .pure a => PMF.pure a
  | .coin l r => (uniformOfFintype Bool).bind fun b => if b then r.pmf else l.pmf

theorem Draw.pmf_bind (d : Draw α) (k : α → Draw β) :
    (d.bind k).pmf = d.pmf.bind fun a => (k a).pmf := by
  induction d with
  | pure a => simp [Draw.bind, pmf]
  | coin l r hl hr =>
    simp only [Draw.bind, pmf, PMF.bind_bind, hl, hr]
    exact congrArg (PMF.bind _) (funext fun b => by cases b <;> rfl)

theorem Draw.pmf_map (d : Draw α) (f : α → β) :
    (d.bind fun a => .pure (f a)).pmf = d.pmf.map f := by
  rw [pmf_bind]
  rfl

private theorem coin_mass (k : Bool → PMF α) (x : α) :
    ((uniformOfFintype Bool).bind k x).toReal =
      ((k false x).toReal + (k true x).toReal) / 2 := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun b _ =>
    ENNReal.mul_ne_top ((uniformOfFintype Bool).apply_ne_top b) ((k b).apply_ne_top x),
    Fintype.sum_bool]
  simp [div_eq_mul_inv, mul_add, mul_comm, add_comm]

open scoped Classical in
theorem Draw.pmf_mass (d : Draw α) (x : α) :
    (d.pmf x).toReal = (d.expect (fun y => if x = y then 1 else 0) : ℝ) := by
  induction d with
  | pure y => by_cases h : x = y <;> simp [pmf, expect, h]
  | coin l r hl hr =>
    rw [pmf, coin_mass]
    simp [expect, hl, hr]

theorem Draw.pmf_eq_of_expect {d e : Draw α} (h : ∀ f, d.expect f = e.expect f) :
    d.pmf = e.pmf := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (d.pmf.apply_ne_top x) (e.pmf.apply_ne_top x)).mp
  rw [pmf_mass, pmf_mass, h]

theorem uniform_maskLaw (w : Nat) : Study.Upstream.Sharing.MaskLaw (uniform w).pmf := by
  intro x
  rw [← Draw.pmf_map]
  apply Draw.pmf_eq_of_expect
  intro f
  rw [Draw.expect_bind]
  exact uniform_sub x f

/-- Average over an independent uniform word. Fixing the word preserves our
mask law, while fixing the mask translates the uniform word bijectively. -/
theorem uniform_pmf_eq (w : Nat) :
    (uniform w).pmf = uniformOfFintype (BitVec w) := by
  let μ := (uniform w).pmf
  let ν := uniformOfFintype (BitVec w)
  have left : ∀ x, μ.map (fun r => x - r) = μ := uniform_maskLaw w
  have right (r : BitVec w) : ν.map (fun x => x - r) = ν :=
    uniformOfFintype_map_equiv (Equiv.mk (fun x => x - r) (fun x => x + r)
      (fun x => BitVec.sub_add_cancel x r) (fun x => BitVec.add_sub_cancel x r))
  have h := PMF.bind_comm ν μ (fun x r => PMF.pure (x - r))
  change (ν.bind fun x => μ.map (fun r => x - r)) =
    (μ.bind fun r => ν.map (fun x => x - r)) at h
  simpa only [left, right, PMF.bind_const] using h

theorem SameOutput.pmf_eq {P : Port Q O E T} {F : Port Q O I J}
    (h : SameOutput P F) (q : Q) :
    (P q).pmf.map Prod.fst = (F q).pmf.map Prod.fst := by
  rw [← Draw.pmf_map, ← Draw.pmf_map]
  apply Draw.pmf_eq_of_expect
  intro f
  rw [Draw.expect_bind, Draw.expect_bind]
  exact h q f

theorem SameOutput.dist_zero [Fintype O] {P : Port Q O E T} {F : Port Q O I J}
    (h : SameOutput P F) (q : Q) :
    dist ((P q).pmf.map Prod.fst) ((F q).pmf.map Prod.fst) = 0 := by
  rw [h.pmf_eq q, dist_self]

theorem Certified.output_dist_zero [Fintype O] {a : Spec Q O I J}
    {P : Bool → Port Q O E T} (c : Certified a P) (p : Bool) (q : Q) :
    dist ((P p q).pmf.map Prod.fst) ((a.ideal p q).pmf.map Prod.fst) = 0 :=
  (c.refines p).sameOutput.dist_zero q

/-- The whole joint view uses only the specified leak as simulator input. -/
theorem LocalLaw.joint_pmf {P : Port Q O E T} {F : Port Q O I Unit}
    {sim : I → Draw (E × T)} (h : LocalLaw P F sim) (q : Q) :
    (P q).pmf = (F q).pmf.bind fun z => (sim z.2.1).pmf.map (z.1, ·) := by
  let ideal := (F q).bind fun z => (sim z.2.1).bind fun v => .pure (z.1, v)
  have he : (P q).pmf = ideal.pmf := by
    apply Draw.pmf_eq_of_expect
    intro f
    simp only [ideal, Draw.expect_bind, Draw.expect]
    exact h q f
  simpa only [ideal, Draw.pmf_bind, Draw.pmf, PMF.map, Function.comp_def] using he

end PortUC
