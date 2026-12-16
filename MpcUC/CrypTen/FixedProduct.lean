import MpcUC.CrypTen.Layer
import MpcUC.CrypTen.ViaBinary
import MpcUC.CrypTen.Square

/-!
# Private products followed by exact power-of-two floor rescaling

These variants use a binary conversion and an arithmetic shift on XOR
shares instead of dividing each arithmetic share. The source multiplication
still happens modulo 2^64. A bound on the complete integer result is
needed for its ordinary signed interpretation, independently of rescaling.
-/
set_option autoImplicit false
namespace CrypTen.FixedProduct
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

structure Source (A : Type) where
  E : Type
  T : Type
  raw : A × A → Word
  exactValue : A × A → Int
  encode : ∀ q, raw q = BitVec.ofInt 64 (exactValue q)
  real : Bool → Port (A × A) Shares E T
  plan : Bool → A → Draw (E × (Word → T))
  joint : (fresh raw).Matches real plan

private theorem encoded_product (x y : Word) :
    x*y = BitVec.ofInt 64 (x.toInt * y.toInt) := by
  have cast (t : Int) : BitVec.ofInt 64 t = (t : Word) := rfl
  rw [cast, Int.cast_mul, ← cast, ← cast, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

def mul : Source Shares :=
  ⟨_,_, Beaver.target, fun q => (left q).toInt * (right q).toInt,
    fun q => encoded_product (left q) (right q), Beaver.real 64, Beaver.plan 64, Beaver.joint 64⟩

def square : Source Word :=
  ⟨_,_, Square.target, fun q => (join q).toInt * (join q).toInt,
    fun q => encoded_product (join q) (join q), Square.real 64, Square.plan 64, Square.joint 64⟩

def dot (n : Nat) : Source (Layer.Input n) :=
  let g := Bilinear.dot 64 n
  ⟨_,_,g.target,Layer.exactDot,Layer.encoded,g.real,g.plan,g.joint⟩

variable {A : Type} (g : Source A) (s : Nat)
def Fits (q : A × A) := -(2^63) ≤ g.exactValue q ∧ g.exactValue q < 2^63
def target (q : A × A) : Word := (g.raw q).sshiftRight s
def contract := fresh (target g s)
def pass (_ : Bool) (_ : A) (v : Word) := v
def real := Sequential.link pass g.real (ViaBinary.real binaryBeaver (.ashr s))
def plan := Sequential.plan pass localMask g.plan (ViaBinary.plan binaryBeaver (.ashr s))

theorem joint : (contract g s).Matches (real g s) (plan g s) := by
  refine Sequential.joint _ pass localMask g.joint (ViaBinary.joint binaryBeaver (.ashr s))
    rfl rfl rfl (marginal _) ?_
  intro q v h
  change join v = g.raw q at h
  have same : Sequential.wire pass q v = v := rfl
  simp only [ViaBinary.contract, ViaBinary.target, same, contract, fresh, h]
  rfl

theorem certified : Certified (contract g s).spec (real g s) :=
  (contract g s).certify (joint g s)
def operator := (contract g s).operator (certified g s)
theorem secure : Realizes (operator g s).protocol (operator g s).ideal :=
  (operator g s).realization

theorem honest (κ : Nat) (p : Bool) (q : A × A) :
    (∃ o, Returns (contract g s).inputs (real g s) κ p q o) ∧
    (∀ o, Returns (contract g s).inputs (real g s) κ p q o → join o = target g s q) :=
  (contract g s).honest (certified g s).correct κ p q

theorem target_signed (q : A × A) (fit : Fits g q) :
    (target g s q).toInt = g.exactValue q / (2 : Int)^s := by
  have h : (g.raw q).toInt = g.exactValue q := by
    rw [g.encode]
    exact BitVec.toInt_ofInt_eq_self (by decide) fit.1 fit.2
  exact (ViaBinary.signed_shift s (g.raw q)).trans (by rw [h])

variable {κ : Nat} {p : Bool} {q : A × A} {o : Shares}
theorem signed (fit : Fits g q) (ret : Returns (contract g s).inputs (real g s) κ p q o) :
    (join o).toInt = g.exactValue q / (2 : Int)^s := by
  rw [(honest g s κ p q).2 o ret, target_signed g s q fit]

theorem error (fit : Fits g q) (ret : Returns (contract g s).inputs (real g s) κ p q o) :
    |(g.exactValue q : ℝ) / (2 : ℝ)^s - (join o).toInt| < (1 : ℝ) := by
  rw [signed g s fit ret]
  exact ViaBinary.floor_error _ _

/-- For two inputs at the same scale, express the bound in real units.
The reference uses the exact product of the encoded integers. -/
theorem decoded (fit : Fits g q) (ret : Returns (contract g s).inputs (real g s) κ p q o) :
    |(g.exactValue q : ℝ) / (2 : ℝ)^(s+s) - (join o).toInt / (2 : ℝ)^s| < 1 / (2 : ℝ)^s := by
  have h : (0 : ℝ) < 2^s := by positivity
  rw [pow_add, div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos h]
  exact div_lt_div_of_pos_right (error g s fit ret) h

end CrypTen.FixedProduct

namespace CrypTen.Layer.Floor
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

variable (s : Nat) {n : Nat}
def contract (n : Nat) :=
  fresh (fun q : Request n => Logic.relu (FixedProduct.target (FixedProduct.dot n) s q))
def real (n : Nat) :=
  Sequential.link pass (FixedProduct.real (FixedProduct.dot n) s) (Activation.real binaryBeaver .relu)
def plan (n : Nat) :=
  Sequential.plan pass localMask (FixedProduct.plan (FixedProduct.dot n) s)
    (Activation.plan binaryBeaver .relu)

theorem joint (n : Nat) : (contract s n).Matches (real s n) (plan s n) := by
  refine Sequential.joint _ pass localMask (FixedProduct.joint _ s)
    (Activation.joint binaryBeaver .relu) rfl rfl rfl (marginal _) ?_
  intro q v h
  change join v = FixedProduct.target (FixedProduct.dot n) s q at h
  change (uniform 64).bind (fun r => Draw.pure (r,Logic.relu (join v) - r)) = _
  rw [h]
  rfl

theorem certified (n : Nat) : Certified (contract s n).spec (real s n) :=
  (contract s n).certify (joint s n)
def operator (n : Nat) := (contract s n).operator (certified s n)
theorem secure (n : Nat) :
    Realizes (operator s n).protocol (operator s n).ideal := (operator s n).realization

theorem honest (κ : Nat) (p : Bool) (q : Request n) :
    (∃ o, Returns (contract s n).inputs (real s n) κ p q o) ∧
    (∀ o, Returns (contract s n).inputs (real s n) κ p q o →
      join o = Logic.relu (FixedProduct.target (FixedProduct.dot n) s q)) :=
  (contract s n).honest (certified s n).correct κ p q

variable {κ : Nat} {p : Bool} {q : Request n} {o : Shares}

theorem signed (fit : Fits q) (ret : Returns (contract s n).inputs (real s n) κ p q o) :
    (join o).toInt = max 0 (exactDot q / (2 : Int)^s) := by
  rw [(honest s κ p q).2 o ret, Logic.relu_signed,
    FixedProduct.target_signed (FixedProduct.dot n) s q fit]
  rfl

theorem error (fit : Fits q) (ret : Returns (contract s n).inputs (real s n) κ p q o) :
    |max 0 ((exactDot q : ℝ) / (2 : ℝ)^s) - (join o).toInt| < (1 : ℝ) := by
  rw [signed s fit ret, Int.cast_max, Int.cast_zero, max_comm (0 : ℝ), max_comm (0 : ℝ)]
  exact lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) (ViaBinary.floor_error _ _)

/-- Input and weights have scale 2^s. After rescaling and ReLU, compare
the decoded output to ReLU of the exact dot of the decoded inputs. -/
theorem decoded (fit : Fits q) (ret : Returns (contract s n).inputs (real s n) κ p q o) :
    |max 0 ((exactDot q : ℝ) / (2 : ℝ)^(s+s)) - (join o).toInt / (2 : ℝ)^s| <
      1 / (2 : ℝ)^s := by
  have h : (0 : ℝ) < 2^s := by positivity
  have bound := div_lt_div_of_pos_right (error s fit ret) h
  rw [pow_add, div_mul_eq_div_div]
  have e : max 0 ((exactDot q : ℝ) / (2 : ℝ)^s / (2 : ℝ)^s) =
      max 0 ((exactDot q : ℝ) / (2 : ℝ)^s) / (2 : ℝ)^s := by
    rw [← max_div_div_right h.le, zero_div]
  rw [e, ← sub_div, abs_div, abs_of_pos h]
  exact bound

end CrypTen.Layer.Floor
