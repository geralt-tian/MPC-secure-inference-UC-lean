import MpcUC.CrypTen.Activation
import MpcUC.CrypTen.Relations

/-!
# Full-domain equality from two sign tests and one ring product

This variant uses the ring-valued absolute value of the modular difference.
Interpreted as an unsigned magnitude r, it lies between 0 and 2^63 inclusive,
even at the signed minimum. The top bit of r-1 tests zero, and the top bit
of -r tests nonzero. Neither test requires a signed no-overflow hypothesis.

The first sign test and the product come from Activation.abs. The second
sign test runs on a local transformation of its fresh arithmetic shares.
The complete subcall records are returned at the outer finish. As in the
other staged operators, each call uses independent ideal preprocessing.
-/
set_option autoImplicit false
namespace CrypTen.TotalEquality
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

inductive Kind where
  | eq
  | ne
  deriving DecidableEq, Repr

variable (a : Adder) (k : Kind)

def test (x y : Word) : Bool :=
  match k with
  | .eq => decide (x.toInt = y.toInt)
  | .ne => decide (x.toInt ≠ y.toInt)

def magnitude (d : Word) : Word := if d.msb then -d else d

theorem magnitude_bounds (d : Word) :
    (magnitude d).toNat ≤ 2^63 ∧ ((magnitude d).toNat = 0 ↔ d = 0) := by
  have lim := d.isLt
  have z : d = 0 ↔ d.toNat = 0 := BitVec.toNat_inj.symm
  rw [z]
  unfold magnitude
  rw [BitVec.msb_eq_decide]
  split
  · rename_i h
    rw [decide_eq_true_eq] at h
    rw [BitVec.toNat_neg]
    omega
  · rename_i h
    rw [decide_eq_true_eq] at h
    omega

def argument (r : Word) : Word := match k with
  | .eq => r - 1
  | .ne => -r

/-- The test is valid at both endpoints of the unsigned magnitude range. -/
theorem formula (x y : Word) :
    Logic.top (argument k (magnitude (x-y))) = test k x y := by
  obtain ⟨lim, zero⟩ := magnitude_bounds (x-y)
  rw [BitVec.sub_eq_iff_eq_add, show (0 : Word) + y = y from BitVec.zero_add y,
    ← BitVec.toInt_inj (x:=x) (y:=y)] at zero
  rw [Logic.top_eq, BitVec.msb_eq_decide]
  cases k
  · simp only [argument, BitVec.toNat_sub, show (1 : Word).toNat = 1 from rfl, test]
    apply decide_eq_decide.mpr
    omega
  · simp only [argument, BitVec.toNat_neg, test]
    apply decide_eq_decide.mpr
    omega

def firstTarget (q : TwoInputs) := magnitude (left q - right q)
def firstContract := fresh firstTarget
def firstReal := Local.thenCall subtract (Activation.real a .abs)
def firstPlan := Local.thenPlan subtract (Activation.plan a .abs)

theorem first_joint : firstContract.Matches (firstReal a) (firstPlan a) := by
  apply Local.then_joint subtract firstContract (Activation.joint a .abs) rfl rfl
  intro q
  have h : Activation.target .abs (Local.applyBoth subtract q) = firstTarget q := by
    change magnitude (join (Local.applyBoth subtract q)) = _
    rw [subtract_eq]
    rfl
  simp only [firstContract, Activation.contract, fresh, h]

/-- Party zero subtracts the public unit exactly once. -/
def wire (p : Bool) (_ : Shares) (r : Word) : Word :=
  match k with
  | .eq => if p then r else r - 1
  | .ne => -r

theorem wired (q : TwoInputs) (v : Shares) :
    join (Sequential.wire (wire k) q v) = argument k (join v) := by
  cases k <;> simp only [Sequential.wire, wire, argument, join, Bool.false_eq_true,
    ↓reduceIte] <;> grind

def target (q : TwoInputs) := Logic.indicator (test k (left q) (right q))
def contract := fresh (target k)
def real := Sequential.link (wire k) (firstReal a) (LTZ.real a)
def plan := Sequential.plan (wire k) localMask (firstPlan a) (LTZ.plan a)

theorem consistent (q : TwoInputs) (v : Shares) (h : firstContract.post q v) :
    LTZ.target (Sequential.wire (wire k) q v) = target k q := by
  change join v = magnitude (left q - right q) at h
  rw [LTZ.target, wired, h, formula]
  rfl

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  refine Sequential.joint _ (wire k) localMask (first_joint a) (LTZ.joint a)
    rfl rfl rfl (marginal _) ?_
  intro q v hv
  simp only [LTZ.contract, contract, fresh, consistent k q v hv]

theorem certified : Certified (contract k).spec (real a k) := (contract k).certify (joint a k)
def operator := (contract k).operator (certified a k)
theorem secure : Realizes (operator a k).protocol (operator a k).ideal :=
  (operator a k).realization

theorem honest (κ : Nat) (p : Bool) (q : TwoInputs) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o →
      join o = Logic.indicator (test k (left q) (right q))) :=
  (contract k).honest (certified a k).correct κ p q

theorem signed {κ : Nat} {p : Bool} {q : TwoInputs} {o : Shares}
    (h : Returns (contract k).inputs (real a k) κ p q o) :
    join o = Logic.indicator (test k (left q) (right q)) :=
  (honest a k κ p q).2 o h

def relation : Relations.Kind := match k with
  | .eq => .eq
  | .ne => .ne

/-- Exact criterion for agreement with the two-comparison arithmetic
formula. The difference of the operands may overflow as a signed word. -/
theorem agreement_iff (q : TwoInputs) :
    Relations.target (relation k) q = target k q ↔ left q - right q ≠ BitVec.intMin 64 := by
  rw [Relations.formula_correct]
  cases k
  · exact Relations.formula_iff .eq (left q) (right q)
  · exact Relations.formula_iff .ne (left q) (right q)

theorem antipodal_example :
    let q : TwoInputs := ((BitVec.intMin 64,0),(0,0))
    target .eq q = 0 ∧ target .ne q = 1 ∧
    Logic.top (argument .eq (firstTarget q)) = false ∧
    Logic.top (argument .ne (firstTarget q)) = true := by decide +kernel

end CrypTen.TotalEquality
