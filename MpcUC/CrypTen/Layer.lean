import MpcUC.Boundary
import MpcUC.CrypTen.Activation
import MpcUC.CrypTen.SPKBeaver
import MpcUC.CrypTen.Bilinear
import MpcUC.CrypTen.Rescale
import Mathlib.Algebra.Order.Group.MinMax

/-!
# From a private dot product to a single ReLU output

The input and weights are additively shared. In the unscaled layer the
ideal simulator sees only the original local input and final local output.
The scaled layer has a different contract. It releases the local raw
dot-product share at the intermediate boundary and specifies the actual
share-dependent distribution of the two signed quotients.
-/
set_option autoImplicit false
namespace CrypTen
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

/-- Expand all 13 packed AND gates, retaining their local Beaver records. -/
def binaryBeaver : Adder :=
  ⟨SPKBeaver.Early, SPKBeaver.Late, SPKBeaver.real, SPKBeaver.plan, SPKBeaver.joint⟩

namespace Layer
open Bilinear
abbrev Input (n : Nat) := Vec 64 n × Vec 64 n
abbrev Request (n : Nat) := Input n × Input n
variable {n : Nat}

def exactDot (q : Request n) : Int :=
  ∑ j, (q.1.1 j + q.2.1 j).toInt * (q.1.2 j + q.2.2 j).toInt

def Fits (q : Request n) :=
  -(2^63) ≤ exactDot q ∧ exactDot q < 2^63

theorem encoded (q : Request n) : (dot 64 n).target q = BitVec.ofInt 64 (exactDot q) := by
  have cast (x : Int) : BitVec.ofInt 64 x = (x : Word) := rfl
  change (∑ j, (q.1.1 j + q.2.1 j) * (q.1.2 j + q.2.2 j)) = _
  rw [cast, exactDot, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, ← cast, ← cast, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem dot_signed (q : Request n) (h : Fits q) :
    ((dot 64 n).target q).toInt = exactDot q := by
  rw [encoded]
  exact BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

def pass (_ : Bool) (_ : Input n) (x : Word) : Word := x

def contract (n : Nat) := fresh (fun q : Request n => Logic.relu ((dot 64 n).target q))

def real (n : Nat) := Sequential.link pass (dot 64 n).real (Activation.real binaryBeaver .relu)

def plan (n : Nat) :=
  Sequential.plan pass localMask (dot 64 n).plan (Activation.plan binaryBeaver .relu)

theorem joint (n : Nat) : (contract n).Matches (real n) (plan n) := by
  refine Sequential.joint _ pass localMask (dot 64 n).joint (Activation.joint binaryBeaver .relu)
    rfl rfl rfl (marginal (dot 64 n).target) ?_
  intro q v h
  change join v = (dot 64 n).target q at h
  change (uniform 64).bind (fun r => Draw.pure (r, Logic.relu (join v) - r)) = _
  rw [h]
  rfl

theorem certified (n : Nat) : Certified (contract n).spec (real n) :=
  (contract n).certify (joint n)

def operator (n : Nat) := (contract n).operator (certified n)

theorem secure (n : Nat) : Realizes (operator n).protocol (operator n).ideal :=
  (operator n).realization

theorem honest (κ : Nat) (p : Bool) (q : Request n) :
    (∃ o, Returns (contract n).inputs (real n) κ p q o) ∧
    (∀ o, Returns (contract n).inputs (real n) κ p q o →
      join o = Logic.relu ((dot 64 n).target q)) :=
  (contract n).honest (certified n).correct κ p q

theorem signed {κ : Nat} {p : Bool} {q : Request n} {o : Shares} (h : Fits q)
    (ret : Returns (contract n).inputs (real n) κ p q o) :
    (join o).toInt = max 0 (exactDot q) := by
  rw [(honest κ p q).2 o ret, Logic.relu_signed, dot_signed q h]

namespace Scaled
variable (d : Rescale.Divisor 64)

def divide (_ : Bool) (_ : Input n) (x : Word) : Word := x.sdiv d.val

def spec (n : Nat) :=
  Sequential.boundary (dot 64 n).contract (Activation.contract .relu) (divide d)

def real (n : Nat) :=
  Sequential.expose (divide d) (dot 64 n).real (Activation.real binaryBeaver .relu)

theorem certified (n : Nat) : Certified (spec d n) (real d n) :=
  Sequential.boundary_certified _ _ (divide d) (dot 64 n).joint
    (Activation.joint binaryBeaver .relu) rfl rfl

def operator (n : Nat) := bundle (Inputs.pair (Input n)) (certified d n)

theorem secure (n : Nat) :
    Realizes (operator d n).protocol (operator d n).ideal := (operator d n).realization

/-- Every honest output comes from a pair of shares of the raw product.
Different sharings of that product can have different rounded results. -/
theorem honest (κ : Nat) (p : Bool) (q : Request n) :
    (∃ o, Returns (Inputs.pair (Input n)) (real d n) κ p q o) ∧
    (∀ o, Returns (Inputs.pair (Input n)) (real d n) κ p q o →
      ∃ b, join b = (dot 64 n).target q ∧
        (join o).toInt = max 0 (Rescale.decode (Rescale.applyShares d b))) := by
  refine ⟨returns_exists _ (certified d n) κ p q, ?_⟩
  intro o ret
  obtain ⟨b,hb,ho⟩ := ret.post (certified d n)
  refine ⟨b,hb,?_⟩
  change join o = Logic.relu (join (Rescale.applyShares d b)) at ho
  rw [ho, Logic.relu_signed]
  rfl

/-- The two-unit error bound depends on the realized shares. Return the
witness and a conditional bound so that wraparound is never assumed away. -/
theorem error {κ : Nat} {p : Bool} {q : Request n} {o : Shares} (h : Fits q)
    (ret : Returns (Inputs.pair (Input n)) (real d n) κ p q o) :
    ∃ b, join b = (dot 64 n).target q ∧
      (join o).toInt = max 0 (Rescale.decode (Rescale.applyShares d b)) ∧
      (Rescale.NoWrap b →
        |max 0 ((exactDot q : ℝ) / d.val.toInt) - (join o).toInt| < (2 : ℝ)) := by
  obtain ⟨b,hb,ho⟩ := (honest d κ p q).2 o ret
  refine ⟨b,hb,ho,?_⟩
  intro hw
  have hv : Rescale.decode b = exactDot q := by
    change (join b).toInt = _
    rw [hb, dot_signed q h]
  have he := Rescale.error_lt_two d b hw
  rw [hv] at he
  rw [ho, Int.cast_max, Int.cast_zero, max_comm (0 : ℝ), max_comm (0 : ℝ)]
  exact lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) he

end Scaled
end Layer
end CrypTen
