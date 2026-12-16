import MpcUC.CrypTen.Beaver
import MpcUC.CrypTen.Compare

/-!
# Secret selection and pairwise extrema

For arithmetic shares of (b,x,y), compute y + b(x-y) with one private
multiplication. The ideal law is fresh over all ring inputs. Interpreting
its output as a choice requires a bit at scale one. In a pairwise min or
max that precondition follows from the comparison protocol.
-/
set_option autoImplicit false
namespace CrypTen
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract

namespace Mux
abbrev Input := Word × Shares
abbrev Request := Input × Input

def args (v : Input) : Shares := (v.1, v.2.1 - v.2.2)
def gate (q : Request) := (args q.1, args q.2)
def target (q : Request) : Word :=
  (q.1.1 + q.2.1) * ((q.1.2.1 + q.2.2.1) - (q.1.2.2 + q.2.2.2)) +
    (q.1.2.2 + q.2.2.2)
def contract := fresh target

theorem formula (q : Request) (b : Bool) (hb : q.1.1 + q.2.1 = Logic.indicator b) :
    target q = if b then q.1.2.1 + q.2.2.1 else q.1.2.2 + q.2.2.2 := by
  cases b <;> simp [target, hb, Logic.indicator, B2A.bit, BitVec.sub_add_cancel]

def shift (q : Request) (v : Shares) : Shares := (v.1 + q.1.2.2, v.2 + q.2.2.2)
def real (p : Bool) : Port Request Shares Input (Beaver.Late 64) := fun q =>
  (Beaver.real 64 p (gate q)).bind fun z => .pure (shift q z.1, own p q, z.2.2)

def plan (p : Bool) (i : Input) :=
  (Beaver.plan 64 p (args i)).bind fun z =>
    Draw.pure (i, fun o : Word => z.2 (o - i.2.2))

theorem shifted_law (q : Request) (f : Shares → Rat) :
    ((Beaver.contract 64).sample (gate q)).expect (fun v => f (shift q v)) =
      (contract.sample q).expect f := by
  have h : target q = Beaver.target (gate q) + (q.1.2.2 + q.2.2.2) := by
    unfold target Beaver.target gate args
    dsimp
    congr 2
    grind
  simp only [Beaver.contract, Beaver.sample, Draw.expect_bind, Draw.expect, shift, Beaver.fresh,
    contract, fresh]
  rw [← uniform_add q.1.2.2 (fun r => f (r, target q - r))]
  have aux (r : Word) : Beaver.target (gate q) - r + q.2.2.2 = target q - (r + q.1.2.2) := by
    rw [h]
    grind
  simp only [aux]

theorem joint : contract.Matches real plan := by
  intro p q f
  have undo (v : Shares) : own p (shift q v) - (own p q).2.2 = own p v := by
    cases p <;> exact BitVec.add_sub_cancel _ _
  have arg : own p (gate q) = args (own p q) := by cases p <;> rfl
  simp only [real, Draw.expect_bind, Draw.expect]
  rw [Beaver.joint 64 p (gate q), ← shifted_law q]
  have l : (Beaver.contract 64).inputs.localInput p (gate q) = args (own p q) := arg
  have r : contract.inputs.localInput p q = own p q := rfl
  simp only [l, r, plan, Draw.expect_bind, Draw.expect, undo]

theorem certified : Certified contract.spec real := contract.certify joint
def operator := contract.operator certified
theorem secure : Realizes operator.protocol operator.ideal := operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Request) :
    (∃ o, Returns contract.inputs real κ p q o) ∧
    (∀ o, Returns contract.inputs real κ p q o → join o = target q) :=
  contract.honest certified.correct κ p q

theorem select {κ : Nat} {p : Bool} {q : Request} {o : Shares}
    (b : Bool) (hb : q.1.1 + q.2.1 = Logic.indicator b)
    (h : Returns contract.inputs real κ p q o) :
    join o = if b then q.1.2.1 + q.2.2.1 else q.1.2.2 + q.2.2.2 :=
  ((honest κ p q).2 o h).trans (formula q b hb)
end Mux

/- Value-only pairwise reductions. Indices and larger reductions need
separate tie policies and composition proofs. -/
namespace Extremum
inductive Kind where
  | lower
  | upper

def wire (k : Kind) (_ : Bool) (xy : Shares) (b : Word) : Mux.Input :=
  (b, match k with | .lower => xy | .upper => (xy.2, xy.1))

def target (k : Kind) (q : TwoInputs) :=
  let test := Logic.lt (left q) (right q)
  match k with
  | .lower => if test then left q else right q
  | .upper => if test then right q else left q

variable (a : Adder) (k : Kind)

def contract := fresh (target k)
def real := Sequential.link (wire k) (Compare.real a) Mux.real
def plan := Sequential.plan (wire k) localMask (Compare.plan a) Mux.plan

theorem consistent (q : TwoInputs) (v : Shares) (h : Compare.contract.post q v) :
    Mux.target (Sequential.wire (wire k) q v) = target k q := by
  rw [Mux.formula (Sequential.wire (wire k) q v) (Logic.lt (left q) (right q)) h]
  cases k <;> rfl

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  refine Sequential.joint _ (wire k) localMask (Compare.joint a) Mux.joint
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
    (safe : ¬ (left q).ssubOverflow (right q))
    (h : Returns (contract k).inputs (real a k) κ p q o) :
    (join o).toInt = match k with
      | .lower => min (left q).toInt (right q).toInt
      | .upper => max (left q).toInt (right q).toInt := by
  rw [(honest a k κ p q).2 o h, target.eq_def, Logic.lt_signed _ _ safe]
  by_cases lt : (left q).toInt < (right q).toInt
  · cases k <;> simp [lt, min_eq_left lt.le, max_eq_right lt.le]
  · have le := le_of_not_gt lt
    cases k <;> simp [lt, min_eq_right le, max_eq_left le]

end Extremum
end CrypTen
