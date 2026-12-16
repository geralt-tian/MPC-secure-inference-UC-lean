import MpcUC.Parallel
import MpcUC.CrypTen.Compare
import MpcUC.CrypTen.Binary

/-!
# Full-range signed order as a CrypTen-style circuit variant

Convert the two operands and their modular difference to binary shares.
The sign of the difference is correct when the signs agree. Otherwise
use the first operand's sign. A single packed private AND switches the
source without opening any of the signs. Finally convert one bit back.
The three A2B calls, AND and B2A use independent preprocessing.
-/
set_option autoImplicit false
namespace CrypTen.TotalOrder
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract (own)

abbrev Triple := Word × Word × Word
abbrev Request := Triple × Triple

/-- Select the first sign for unlike signs and the difference sign otherwise. -/
def correction (x y d : Word) := (x ^^^ y) &&& (x ^^^ d)
def corrected (x y d : Word) := Logic.top (d ^^^ correction x y d)

theorem switch_sign (x y d : Word) :
    corrected x y d = if Logic.top x = Logic.top y then Logic.top d else Logic.top x := by
  simp only [corrected, correction, Logic.top_eq, BitVec.msb_xor, BitVec.msb_and]
  cases x.msb <;> cases y.msb <;> cases d.msb <;> rfl

theorem lt_correct (x y : Word) :
    corrected x y (x-y) = decide (x.toInt < y.toInt) := by
  rw [switch_sign]
  split
  · rename_i same
    rw [Logic.top_negative, Logic.top_negative] at same
    have bound : ¬ x.ssubOverflow y := by
      have hx := BitVec.le_toInt x
      have hy := BitVec.le_toInt y
      have ux := BitVec.toInt_lt (x := x)
      have uy := BitVec.toInt_lt (x := y)
      simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h : x.toInt < 0 <;> simp [h] at same <;> omega
    exact Logic.lt_signed x y bound
  · rename_i diff
    simp only [Logic.top_negative] at diff ⊢
    by_cases h : x.toInt < 0 <;> simp [h] at diff ⊢ <;> omega

/-- The simple subtraction test disagrees on both orders of this pair. -/
theorem overflow_example :
    let x := BitVec.intMin 64
    let y := (1 : Word)
    Logic.lt x y = false ∧ Logic.lt y x = true ∧
      corrected x y (x-y) = true ∧ corrected y x (y-x) = false := by decide +kernel

namespace BinaryStage
def args (_ : Bool) (v : Triple) : Shares :=
  (v.1 ^^^ v.2.1, v.1 ^^^ v.2.2)
def feed := Local.applyBoth args
def gate : Contract Triple Request Word where
  inputs := Inputs.pair Triple
  sample q := (Binary.contract 64).sample (feed q)
  post q o := Binary.post (feed q) o
  sound q := (Binary.contract 64).sound (feed q)

def andReal := Local.thenCall args (Binary.real 64)
def andPlan := Local.thenPlan args (Binary.plan 64)
theorem gate_joint : gate.Matches andReal andPlan :=
  Local.then_joint args gate (Binary.joint 64) rfl rfl (fun _ => rfl)

theorem mask (p : Bool) (q : Request) (f : Word → Rat) :
    (gate.sample q).expect (fun v => f (own p v)) = (uniform 64).expect f := by
  simp only [gate, Binary.contract, Binary.sample, Binary.fresh, Draw.expect_bind, Draw.expect]
  cases p
  · rfl
  · exact Binary.uniform_xor _ f

def clear (q : Request) : Triple :=
  (q.1.1 ^^^ q.2.1, q.1.2.1 ^^^ q.2.2.1, q.1.2.2 ^^^ q.2.2.2)

theorem gate_correct (q : Request) (o : Shares) (h : gate.post q o) :
    o.1 ^^^ o.2 = correction (clear q).1 (clear q).2.1 (clear q).2.2 := by
  change o.1 ^^^ o.2 = Binary.target (feed q) at h
  rw [h]
  simp only [Binary.target, feed, Local.applyBoth, args, correction, clear]
  congr 1 <;> ac_rfl

variable (flip : Bool)
def pick (p : Bool) (i : Triple) (m : Word) : Bool :=
  Logic.top (i.2.2 ^^^ m) ^^ (if p then false else flip)
def value (q : Request) : Word :=
  let v := clear q
  Logic.indicator (corrected v.1 v.2.1 v.2.2 ^^ flip)

theorem pick_correct (q : Request) (v : Shares) (h : gate.post q v) :
    (pick flip false q.1 v.1 ^^ pick flip true q.2 v.2) =
      (corrected (clear q).1 (clear q).2.1 (clear q).2.2 ^^ flip) := by
  rw [corrected, ← gate_correct q v h]
  simp only [pick, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, clear, ← Logic.top_shares]
  simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc]

def real := Sequential.link (pick flip) andReal (B2A.real 64)
def plan := Sequential.plan (pick flip) localMask andPlan (B2A.plan 64)

theorem joint : (fresh (value flip)).Matches (real flip) (plan flip) := by
  refine Sequential.joint _ (pick flip) localMask gate_joint (B2A.joint 64)
    rfl rfl rfl mask ?_
  intro q v h
  simp only [B2A.contract, B2A.sample, Sequential.wire, pick_correct flip q v h, fresh]
  rfl
end BinaryStage

namespace Convert
open Parallel
def contract := Parallel.contract SPKShares.contract
  (Parallel.contract SPKShares.contract SPKShares.contract)
def masks := independent (uniform 64) (independent (uniform 64) (uniform 64))
variable (a : Adder)

def real := Parallel.real a.real (Parallel.real a.real a.real)
def plan := Parallel.plan a.plan (Parallel.plan a.plan a.plan)
theorem joint : contract.Matches (real a) (plan a) :=
  Parallel.joint a.joint (Parallel.joint a.joint a.joint rfl rfl) rfl rfl

theorem mask (p : Bool) (q : Request) (f : Triple → Rat) :
    (contract.sample q).expect (fun v => f (own p v)) = masks.expect f := by
  have h : ∀ p q (g : Word → Rat), (SPKShares.contract.sample q).expect
      (fun v => g (own p v)) = (uniform 64).expect g := SPKShares.marginal
  exact Parallel.marginal (a := SPKShares.contract)
    (b := Parallel.contract SPKShares.contract SPKShares.contract)
    h (Parallel.marginal (a := SPKShares.contract) (b := SPKShares.contract) h h) p q f

def sums (q : Request) : Triple :=
  (q.1.1 + q.2.1,q.1.2.1 + q.2.2.1,q.1.2.2 + q.2.2.2)

theorem correct (q v : Request) (h : contract.post q v) :
    BinaryStage.clear v = sums q :=
  Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

variable (flip : Bool)

def route (_ : Bool) (_ : Triple) (o : Triple) := o
def value (q : Request) :=
  Logic.indicator (corrected (sums q).1 (sums q).2.1 (sums q).2.2 ^^ flip)
def fullReal := Sequential.link route (real a) (BinaryStage.real flip)
def fullPlan := Sequential.plan route (fun _ _ => masks) (plan a) (BinaryStage.plan flip)

theorem full_joint : (fresh (value flip)).Matches (fullReal a flip) (fullPlan a flip) := by
  refine Sequential.joint _ route (fun _ _ => masks) (joint a) (BinaryStage.joint flip)
    rfl rfl rfl mask ?_
  intro q v h
  have same : Sequential.wire route q v = v := rfl
  simp only [same, fresh, BinaryStage.value, correct q v h, value]
end Convert

inductive Kind where
  | lt | gt | ge | le
  deriving Repr, DecidableEq

variable (a : Adder) (k : Kind)

def flip : Bool := match k with | .ge | .le => true | _ => false
def prep (_ : Bool) (i : Shares) : Triple :=
  match k with
  | .lt | .ge => (i.1,i.2,i.1-i.2)
  | .gt | .le => (i.2,i.1,i.2-i.1)

def test (x y : Int) : Bool :=
  match k with
  | .lt => decide (x < y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .le => decide (x ≤ y)

def target (q : TwoInputs) := Logic.indicator (test k (left q).toInt (right q).toInt)

theorem formula (q : TwoInputs) :
    Convert.value (flip k) (Local.applyBoth (prep k) q) = target k q := by
  have direct : (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = left q - right q := subtract_eq q
  have reverse : (q.1.2 - q.1.1) + (q.2.2 - q.2.1) = right q - left q := by
    unfold left right
    grind
  cases k <;>
    simp only [Convert.value, Convert.sums, Local.applyBoth, prep, flip, direct, reverse,
      target, test] <;>
    simp only [left, right, lt_correct, Bool.xor_false, Bool.xor_true] <;>
    congr 1 <;> grind

def contract := fresh (target k)
def real := Local.thenCall (prep k) (Convert.fullReal a (flip k))
def plan := Local.thenPlan (prep k) (Convert.fullPlan a (flip k))

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  apply Local.then_joint (prep k) _ (Convert.full_joint a (flip k)) rfl rfl
  intro q
  simp only [fresh, formula, contract]

theorem certified : Certified (contract k).spec (real a k) :=
  (contract k).certify (joint a k)
def operator := (contract k).operator (certified a k)
theorem secure : Realizes (operator a k).protocol (operator a k).ideal :=
  (operator a k).realization

theorem honest (κ : Nat) (p : Bool) (q : TwoInputs) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o →
      join o = Logic.indicator (test k (left q).toInt (right q).toInt)) :=
  (contract k).honest (certified a k).correct κ p q

end CrypTen.TotalOrder
