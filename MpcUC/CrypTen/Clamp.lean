import MpcUC.CrypTen.TotalOrder
import MpcUC.CrypTen.Mux
import Mathlib.Algebra.Order.Field.Basic

/-!
# Full-domain two-party extrema, public clipping and bounded activations

A fresh signed comparison drives a secret mux. First take the maximum
against a public lower threshold, then the minimum against a public upper
threshold. The selected value is never opened. Both stages preserve their
full local records at completion and use independent ideal preprocessing.

The ReLU6 and Hardtanh corollaries use an integer scale. The public cutoffs
must fit in signed 64 bits. The inputs can be any signed word, including
the minimum. Selectors have scale one, so no rescaling is needed.
-/
set_option autoImplicit false
namespace CrypTen
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

namespace TotalExtremum
variable (a : Adder) (k : Extremum.Kind)

/-- Pairwise value selection, without an index output. -/
def choose (x y : Word) : Word :=
  match k with
  | .lower => if x.toInt < y.toInt then x else y
  | .upper => if x.toInt < y.toInt then y else x

theorem choose_signed (x y : Word) :
    (choose k x y).toInt = match k with
      | .lower => min x.toInt y.toInt
      | .upper => max x.toInt y.toInt := by
  by_cases h : x.toInt < y.toInt
  · cases k <;> simp [choose, h, min_eq_left h.le, max_eq_right h.le]
  · have g := le_of_not_gt h
    cases k <;> simp [choose, h, min_eq_right g, max_eq_left g]

def target (q : TwoInputs) : Word := choose k (left q) (right q)
def contract := fresh (target k)
def real := Sequential.link (Extremum.wire k) (TotalOrder.real a .lt) Mux.real
def plan := Sequential.plan (Extremum.wire k) localMask (TotalOrder.plan a .lt) Mux.plan

theorem consistent (q : TwoInputs) (v : Shares) (h : (TotalOrder.contract .lt).post q v) :
    Mux.target (Sequential.wire (Extremum.wire k) q v) = target k q := by
  rw [Mux.formula (Sequential.wire (Extremum.wire k) q v)
    (decide ((left q).toInt < (right q).toInt)) h]
  cases k <;> simp [target, choose, left, right, Sequential.wire, Extremum.wire]

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  refine Sequential.joint _ (Extremum.wire k) localMask (TotalOrder.joint a .lt) Mux.joint
    rfl rfl rfl (marginal _) ?_
  intro q v hv
  simp only [Mux.contract, contract, fresh, consistent k q v hv]

theorem certified : Certified (contract k).spec (real a k) := (contract k).certify (joint a k)
def operator := (contract k).operator (certified a k)
theorem secure : Realizes (operator a k).protocol (operator a k).ideal :=
  (operator a k).realization

theorem honest (κ : Nat) (p : Bool) (q : TwoInputs) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o → join o = target k q) :=
  (contract k).honest (certified a k).correct κ p q

theorem signed {κ : Nat} {p : Bool} {q : TwoInputs} {o : Shares}
    (h : Returns (contract k).inputs (real a k) κ p q o) :
    (join o).toInt = match k with
      | .lower => min (left q).toInt (right q).toInt
      | .upper => max (left q).toInt (right q).toInt := by
  rw [(honest a k κ p q).2 o h, target, choose_signed]
  cases k <;> rfl

end TotalExtremum

namespace Clamp
open TotalExtremum (choose choose_signed)

variable (a : Adder) (lo hi : Word)

/-- Inject each public threshold exactly once. -/
def pack (t : Word) (p : Bool) (x : Word) : Shares := (x, if p then 0 else t)

def firstTarget (q : Shares) := choose .upper (join q) lo
def firstContract := fresh (firstTarget lo)
def firstReal := Local.thenCall (pack lo) (TotalExtremum.real a .upper)
def firstPlan := Local.thenPlan (pack lo) (TotalExtremum.plan a .upper)

theorem first_joint :
    (firstContract lo).Matches (firstReal a lo) (firstPlan a lo) := by
  apply Local.then_joint (pack lo) _ (TotalExtremum.joint a .upper) rfl rfl
  intro q
  have h : TotalExtremum.target .upper (Local.applyBoth (pack lo) q) = firstTarget lo q := by
    simp [TotalExtremum.target, firstTarget, Local.applyBoth, pack, left, right, join]
  simp only [firstContract, TotalExtremum.contract, fresh, h]

def wire (p : Bool) (_ : Word) (x : Word) := pack hi p x

def target (q : Shares) := choose .lower (firstTarget lo q) hi
def contract := fresh (target lo hi)
def real := Sequential.link (wire hi) (firstReal a lo) (TotalExtremum.real a .lower)
def plan := Sequential.plan (wire hi) localMask (firstPlan a lo) (TotalExtremum.plan a .lower)

theorem consistent (q v : Shares) (h : (firstContract lo).post q v) :
    TotalExtremum.target .lower (Sequential.wire (wire hi) q v) = target lo hi q := by
  change join v = firstTarget lo q at h
  rw [target, ← h]
  simp [TotalExtremum.target, Sequential.wire, wire, pack, left, right, join]

theorem joint : (contract lo hi).Matches (real a lo hi) (plan a lo hi) := by
  refine Sequential.joint _ (wire hi) localMask (first_joint a lo) (TotalExtremum.joint a .lower)
    rfl rfl rfl (marginal _) ?_
  intro q v hv
  simp only [TotalExtremum.contract, contract, fresh, consistent lo hi q v hv]

theorem certified : Certified (contract lo hi).spec (real a lo hi) :=
  (contract lo hi).certify (joint a lo hi)
def operator := (contract lo hi).operator (certified a lo hi)
theorem secure : Realizes (operator a lo hi).protocol (operator a lo hi).ideal :=
  (operator a lo hi).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns (contract lo hi).inputs (real a lo hi) κ p q o) ∧
    (∀ o, Returns (contract lo hi).inputs (real a lo hi) κ p q o → join o = target lo hi q) :=
  (contract lo hi).honest (certified a lo hi).correct κ p q

variable {κ : Nat} {p : Bool} {q o : Shares}

theorem formula (q : Shares) :
    (target lo hi q).toInt = min (max (join q).toInt lo.toInt) hi.toInt := by
  simp only [target, firstTarget, choose_signed]

theorem signed (h : Returns (contract lo hi).inputs (real a lo hi) κ p q o) :
    (join o).toInt = min (max (join q).toInt lo.toInt) hi.toInt := by
  rw [(honest a lo hi κ p q).2 o h, formula]

theorem bounds (order : lo.toInt ≤ hi.toInt)
    (h : Returns (contract lo hi).inputs (real a lo hi) κ p q o) :
    lo.toInt ≤ (join o).toInt ∧ (join o).toInt ≤ hi.toInt := by
  rw [signed a lo hi h]
  exact ⟨le_min (le_max_right _ _) order, min_le_right _ _⟩

/-- Decode at any common positive scale for the input and the thresholds. -/
theorem decoded (h : Returns (contract lo hi).inputs (real a lo hi) κ p q o)
    (d : ℚ) (hd : 0 < d) :
    ((join o).toInt : ℚ) / d =
      min (max (((join q).toInt : ℚ) / d) ((lo.toInt : ℚ) / d)) ((hi.toInt : ℚ) / d) := by
  rw [signed a lo hi h, Int.cast_min, Int.cast_max, ← min_div_div_right hd.le,
    ← max_div_div_right hd.le]

variable (s : Int)

/-- The service is defined for all public words. Numerical corollaries
below require a positive scale and representable public endpoints. -/
def relu6 := operator a 0 (BitVec.ofInt 64 (6*s))
def hardtanh := operator a (BitVec.ofInt 64 (-s)) (BitVec.ofInt 64 s)

theorem relu6_secure : Realizes (relu6 a s).protocol (relu6 a s).ideal :=
  secure a _ _

theorem hardtanh_secure : Realizes (hardtanh a s).protocol (hardtanh a s).ideal :=
  secure a _ _

theorem relu6_signed (hs : 0 < s) (fit : 6*s < 2^63)
    (h : Returns (contract 0 (BitVec.ofInt 64 (6*s))).inputs
      (real a 0 (BitVec.ofInt 64 (6*s))) κ p q o) :
    (join o).toInt = min (max (join q).toInt 0) (6*s) := by
  rw [signed a _ _ h, BitVec.toInt_ofInt_eq_self (by decide) (by omega) fit]
  rfl

theorem hardtanh_signed (hs : 0 < s) (fit : s < 2^63)
    (h : Returns (contract (BitVec.ofInt 64 (-s)) (BitVec.ofInt 64 s)).inputs
      (real a (BitVec.ofInt 64 (-s)) (BitVec.ofInt 64 s)) κ p q o) :
    (join o).toInt = min (max (join q).toInt (-s)) s := by
  rw [signed a _ _ h, BitVec.toInt_ofInt_eq_self (n := -s) (by decide) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) fit]

theorem relu6_decoded (hs : 0 < s) (fit : 6*s < 2^63)
    (h : Returns (contract 0 (BitVec.ofInt 64 (6*s))).inputs
      (real a 0 (BitVec.ofInt 64 (6*s))) κ p q o) :
    ((join o).toInt : ℚ) / s = min (max (((join q).toInt : ℚ) / s) 0) 6 := by
  have pos : (0 : ℚ) < s := Int.cast_pos.mpr hs
  rw [relu6_signed a s hs fit h, Int.cast_min, Int.cast_max, Int.cast_zero, Int.cast_mul,
    Int.cast_ofNat, ← min_div_div_right pos.le, ← max_div_div_right pos.le, zero_div,
    mul_div_cancel_right₀ _ pos.ne']

theorem hardtanh_decoded (hs : 0 < s) (fit : s < 2^63)
    (h : Returns (contract (BitVec.ofInt 64 (-s)) (BitVec.ofInt 64 s)).inputs
      (real a (BitVec.ofInt 64 (-s)) (BitVec.ofInt 64 s)) κ p q o) :
    ((join o).toInt : ℚ) / s = min (max (((join q).toInt : ℚ) / s) (-1)) 1 := by
  have pos : (0 : ℚ) < s := Int.cast_pos.mpr hs
  rw [hardtanh_signed a s hs fit h, Int.cast_min, Int.cast_max, Int.cast_neg,
    ← min_div_div_right pos.le, ← max_div_div_right pos.le, neg_div, div_self pos.ne']

/-- Boundary values at the common scale 2^16. -/
theorem endpoint_example :
    target 0 393216 (BitVec.intMin 64,0) = 0 ∧
    target 0 393216 (BitVec.intMax 64,0) = 393216 ∧
    target (-65536) 65536 (BitVec.intMin 64,0) = -65536 ∧
    target (-65536) 65536 (BitVec.intMax 64,0) = 65536 := by decide +kernel

end Clamp
end CrypTen
