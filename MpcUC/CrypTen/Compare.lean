import MpcUC.CrypTen.Logic
import MpcUC.CrypTen.SPKShares

/-!
# From XOR shares to signed comparisons, CrypTen §A.1.3–4

The first conversion can be instantiated by any certified implementation
with the stated fresh XOR output distribution. The observer sees its entire
local adder transcript, its binary share, and the single-bit B2A record.
-/
set_option autoImplicit false
namespace CrypTen
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

structure Adder where
  E : Type
  T : Type
  real : Bool → Port Shares Shares E T
  plan : Bool → Word → Draw (E × (Word → T))
  joint : SPKShares.contract.Matches real plan

def idealAND : Adder :=
  ⟨SPKShares.Early, SPKShares.Late, SPKShares.real, SPKShares.plan, SPKShares.joint⟩

namespace LTZ
variable (a : Adder)

def target (q : Shares) := Logic.indicator (Logic.top (join q))
def contract := fresh target

def wire (_ : Bool) (_ : Word) (v : Word) := Logic.top v
def real := Sequential.link wire a.real (B2A.real 64)
def plan := Sequential.plan wire localMask a.plan (B2A.plan 64)

theorem consistent (q v : Shares) (h : SPKShares.contract.post q v) :
    (B2A.contract 64).sample (Sequential.wire wire q v) = contract.sample q := by
  change v.1 ^^^ v.2 = join q at h
  change (uniform 64).bind (fun m => Draw.pure (B2A.split
    (B2A.bit 64 (Logic.top v.1 ^^ Logic.top v.2)) m)) = _
  rw [Logic.top_shares, h]
  rfl

theorem joint : contract.Matches (real a) (plan a) :=
  Sequential.joint contract wire localMask a.joint (B2A.joint 64)
    rfl rfl rfl SPKShares.marginal consistent

theorem certified : Certified contract.spec (real a) := contract.certify (joint a)
def operator : Operator := contract.operator (certified a)
theorem secure : Realizes (operator a).protocol (operator a).ideal :=
  (operator a).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns contract.inputs (real a) κ p q o) ∧
    (∀ o, Returns contract.inputs (real a) κ p q o →
      join o = Logic.indicator (decide ((join q).toInt < 0))) := by
  rw [← Logic.top_negative]
  exact contract.honest (certified a).correct κ p q

end LTZ

namespace Compare
variable (a : Adder)

def target (q : TwoInputs) := Logic.indicator (Logic.lt (left q) (right q))
def contract := fresh target
def real := Local.thenCall subtract (LTZ.real a)
def plan := Local.thenPlan subtract (LTZ.plan a)

theorem joint : contract.Matches (real a) (plan a) := by
  apply Local.then_joint subtract contract (LTZ.joint a) rfl rfl
  intro q
  have h : LTZ.target (Local.applyBoth subtract q) = target q := by
    unfold LTZ.target
    rw [subtract_eq]
    rfl
  simp only [LTZ.contract, contract, fresh, h]

theorem certified : Certified contract.spec (real a) := contract.certify (joint a)
def operator : Operator := contract.operator (certified a)
theorem secure : Realizes (operator a).protocol (operator a).ideal :=
  (operator a).realization

/-- The unconditional output is the sign of the modular difference. -/
theorem honest (κ : Nat) (p : Bool) (q : TwoInputs) :
    (∃ o, Returns contract.inputs (real a) κ p q o) ∧
    (∀ o, Returns contract.inputs (real a) κ p q o → join o = target q) :=
  contract.honest (certified a).correct κ p q

theorem signed {κ : Nat} {p : Bool} {q : TwoInputs} {o : Shares}
    (noOverflow : ¬ (left q).ssubOverflow (right q))
    (h : Returns contract.inputs (real a) κ p q o) :
    join o = Logic.indicator (decide ((left q).toInt < (right q).toInt)) := by
  rw [(honest a κ p q).2 o h, target, Logic.lt_signed _ _ noOverflow]

end Compare
end CrypTen
