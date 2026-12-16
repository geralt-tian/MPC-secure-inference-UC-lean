import MpcUC.CrypTen.LocalBinary
import MpcUC.CrypTen.Compare
import MpcUC.CrypTen.WordB2A

/-!
# Applying a public bit operation to an additively shared word

The first stage produces XOR shares. Each party applies the specified
local map. The second stage converts every transformed bit back. Even
for a non-injective operation the final additive split is fresh. In
particular, arithmetic right shift gives an exact signed floor by a
power of two, with no assumption on the two input shares.
-/
set_option autoImplicit false
namespace CrypTen.ViaBinary
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open LocalBinary (Unary)

variable (a : Adder) (k : Unary 64)
def wire (p : Bool) (_ : Word) (v : Word) := LocalBinary.step k p v
def target (q : Shares) := LocalBinary.target k (join q)
def contract := fresh (target k)
def real := Sequential.link (wire k) a.real (WordB2A.real 64)
def plan := Sequential.plan (wire k) localMask a.plan (WordB2A.plan 64)

theorem consistent (q v : Shares) (h : SPKShares.contract.post q v) :
    (WordB2A.contract 64).sample (Sequential.wire (wire k) q v) = (contract k).sample q := by
  have e : WordB2A.target (Sequential.wire (wire k) q v) = target k q :=
    (LocalBinary.correct k v).trans (congrArg (LocalBinary.target k) h)
  simp only [WordB2A.contract, WordGate.contract, e, contract, fresh]

theorem joint : (contract k).Matches (real a k) (plan a k) :=
  Sequential.joint _ (wire k) localMask a.joint (WordB2A.joint 64)
    rfl rfl rfl SPKShares.marginal (consistent k)

theorem certified : Certified (contract k).spec (real a k) :=
  (contract k).certify (joint a k)
def operator := (contract k).operator (certified a k)
theorem secure : Realizes (operator a k).protocol (operator a k).ideal :=
  (operator a k).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o →
      join o = LocalBinary.target k (join q)) :=
  (contract k).honest (certified a k).correct κ p q

theorem signed_shift (s : Nat) (x : Word) :
    (LocalBinary.target (.ashr s) x).toInt = x.toInt / (2 : Int)^s := by
  change (x.sshiftRight s).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rfl

theorem floor {κ : Nat} {p : Bool} {q o : Shares} (s : Nat)
    (ret : Returns (contract (.ashr s)).inputs (real a (.ashr s)) κ p q o) :
    (join o).toInt = (join q).toInt / (2 : Int)^s := by
  rw [(honest a (.ashr s) κ p q).2 o ret, signed_shift]

theorem floor_error (x : Int) (s : Nat) :
    |(x : ℝ) / (2 : ℝ)^s - ((x / (2 : Int)^s : Int) : ℝ)| < 1 := by
  have hr : (0 : ℝ) < 2^s := by positivity
  have hi : (0 : Int) < 2^s := by positivity
  have le : ((x / (2 : Int)^s : Int) : ℝ) ≤ (x : ℝ) / 2^s := by
    apply (le_div_iff₀ hr).mpr
    exact_mod_cast Int.ediv_mul_le x hi.ne'
  rw [abs_of_nonneg (sub_nonneg.mpr le), sub_lt_iff_lt_add', div_lt_iff₀ hr]
  exact_mod_cast Int.lt_ediv_add_one_mul_self x hi

/-- The same 64-bit input split as Rescale.wrap_sign_flip. Signed
truncation of the reconstructed word returns -2 even on this split. -/
theorem wrap_example :
    let m : Word := 9223372036854710272
    (target (.ashr 16) (m,m)).toInt = -2 := by decide +kernel

/-- On negative nonmultiples, floor and truncation toward zero differ. -/
theorem rounding_example :
    (target (.ashr 1) (-3,0)).toInt = -2 ∧ (-3 : Int).tdiv 2 = -1 := by decide +kernel

end CrypTen.ViaBinary
