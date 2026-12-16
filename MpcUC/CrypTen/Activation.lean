import MpcUC.CrypTen.Compare
import MpcUC.CrypTen.Beaver
import Mathlib.Algebra.Order.Field.Basic

/-!
# A composed scalar activation, with the complete local subcall records

The strict branch evaluates [0 < x] through [0 - x < 0]. The nonnegative
branch evaluates [x ≥ 0] by complementing the sign bit. A third branch
multiplies by +1 or −1 for absolute value. All masks are ring integers at
scale one, so no fixed-point truncation follows this multiplication.
-/
set_option autoImplicit false
namespace CrypTen.Activation
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Logic

inductive Kind where
  | strict
  | relu
  | abs
  deriving DecidableEq, Repr

def input (k : Kind) (_ : Bool) (x : Word) : Word :=
  if k = .strict then -x else x

def test (k : Kind) (x : Word) := indicator (top (input k false x))

def testContract (k : Kind) := fresh (fun q : Shares => test k (join q))

def testReal (a : Adder) (k : Kind) := Local.thenCall (input k) (LTZ.real a)
def testPlan (a : Adder) (k : Kind) := Local.thenPlan (input k) (LTZ.plan a)

theorem test_joint (a : Adder) (k : Kind) :
    (testContract k).Matches (testReal a k) (testPlan a k) := by
  apply Local.then_joint (input k) _ (LTZ.joint a) rfl rfl
  intro q
  have h : LTZ.target (Local.applyBoth (input k) q) = test k (join q) := by
    unfold LTZ.target test
    have same : join (Local.applyBoth (input k) q) = input k false (join q) := by
      cases k
      · exact neg_eq q
      · rfl
      · rfl
    rw [same]
  simp only [LTZ.contract, testContract, fresh, h]

/-- Local selector shares. Public constants go to party zero only. -/
def wire (k : Kind) (p : Bool) (x b : Word) : Shares :=
  let one : Word := if p then 0 else 1
  (x, match k with
      | .strict => b
      | .relu => one - b
      | .abs => one - 2 * b)

def target (k : Kind) (q : Shares) : Word :=
  let x := join q
  match k with
  | .strict => x * indicator (top (-x))
  | .relu => Logic.relu x
  | .abs => if x.msb then -x else x

def contract (k : Kind) := fresh (target k)

theorem multiply (k : Kind) (q b : Shares) (h : (testContract k).post q b) :
    Beaver.target (Sequential.wire (wire k) q b) = target k q := by
  change b.1 + b.2 = test k (join q) at h
  cases k
  · change join q * (b.1 + b.2) = _
    rw [h]
    rfl
  · change join q * (1 - b.1 + (0 - b.2)) = Logic.relu (join q)
    rw [show 1 - b.1 + (0 - b.2) = 1 - (b.1 + b.2) by grind, h]
    exact nonnegative (join q)
  · change join q * (1 - 2 * b.1 + (0 - 2 * b.2)) = _
    rw [show 1 - 2 * b.1 + (0 - 2 * b.2) = 1 - 2 * (b.1 + b.2) by grind, h]
    cases e : (join q).msb <;>
      simp [test, input, target, indicator, B2A.bit, top_eq, e]
    grind

def real (a : Adder) (k : Kind) :=
  Sequential.link (wire k) (testReal a k) (Beaver.real 64)

def plan (a : Adder) (k : Kind) :=
  Sequential.plan (wire k) localMask (testPlan a k) (Beaver.plan 64)

theorem joint (a : Adder) (k : Kind) : (contract k).Matches (real a k) (plan a k) := by
  refine Sequential.joint _ (wire k) localMask (test_joint a k) (Beaver.joint 64)
    rfl rfl rfl (marginal _) ?_
  intro q b h
  simp only [Beaver.contract, Beaver.sample, multiply k q b h]
  rfl

theorem certified (a : Adder) (k : Kind) : Certified (contract k).spec (real a k) :=
  (contract k).certify (joint a k)

def operator (a : Adder) (k : Kind) : Operator := (contract k).operator (certified a k)

theorem secure (a : Adder) (k : Kind) :
    Realizes (operator a k).protocol (operator a k).ideal := (operator a k).realization

theorem honest (a : Adder) (k : Kind) (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o → join o = target k q) :=
  (contract k).honest (certified a k).correct κ p q

variable {a : Adder} {κ : Nat} {p : Bool} {q o : Shares}

theorem strict_signed (h : Returns (contract .strict).inputs (real a .strict) κ p q o)
    (safe : join q ≠ BitVec.intMin 64) :
    (join o).toInt = max 0 (join q).toInt := by
  rw [(honest a .strict κ p q).2 o h, target, strict_sub _ safe, relu_signed]

theorem relu_signed_output (h : Returns (contract .relu).inputs (real a .relu) κ p q o) :
    (join o).toInt = max 0 (join q).toInt := by
  rw [(honest a .relu κ p q).2 o h]
  exact relu_signed (join q)

theorem abs_signed (h : Returns (contract .abs).inputs (real a .abs) κ p q o)
    (safe : join q ≠ BitVec.intMin 64) : (join o).toInt = |(join q).toInt| := by
  rw [(honest a .abs κ p q).2 o h, target]
  change (if (join q).msb then -join q else join q).toInt = _
  cases e : (join q).msb
  · exact (abs_of_nonneg (BitVec.toInt_nonneg_of_msb_false e)).symm
  · exact (BitVec.toInt_neg_of_ne_intMin safe).trans
      (abs_of_neg (BitVec.toInt_neg_of_msb_true e)).symm

/-- Exact rational decoding at every positive scale. No quantization
assumption about an earlier floating-point input is needed. -/
theorem relu_decoded (h : Returns (contract .relu).inputs (real a .relu) κ p q o)
    (scale : ℚ) (hs : 0 < scale) :
    ((join o).toInt : ℚ) / scale = max 0 (((join q).toInt : ℚ) / scale) := by
  rw [relu_signed_output h, Int.cast_max, Int.cast_zero, ← max_div_div_right hs.le, zero_div]

end CrypTen.Activation
