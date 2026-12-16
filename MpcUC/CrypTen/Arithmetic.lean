import MpcUC.Sequential
import MpcUC.CrypTen.B2A

/-!
# Local arithmetic and sharing interfaces for CrypTen

The word layer operates in Z/(2^64). All shares use a common scale for
addition. A public coefficient is an integer in ring units. Fractional
multiplication and subsequent truncation require separate bounds.
-/
set_option autoImplicit false
namespace CrypTen
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Word := BitVec 64
abbrev Shares := Word × Word
abbrev TwoInputs := Shares × Shares

def join (q : Shares) : Word := q.1 + q.2
def left (q : TwoInputs) : Word := q.1.1 + q.2.1
def right (q : TwoInputs) : Word := q.1.2 + q.2.2

/-- A fresh additive sharing of the target, independent of the input shares. -/
def fresh {A : Type} (target : A × A → Word) : Contract A (A × A) Word where
  inputs := Inputs.pair A
  sample q := (uniform 64).bind fun m => .pure (m, target q - m)
  post q o := join o = target q
  sound := by
    intro q
    simp only [Draw.all_bind, Draw.All, join]
    generalize uniform 64 = d
    induction d with
    | pure m => exact (BitVec.add_comm m _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

def localMask {A : Type} (_ : Bool) (_ : A) := uniform 64

theorem marginal {A : Type} (target : A × A → Word) (p : Bool) (q : A × A)
    (f : Word → Rat) :
    ((fresh target).sample q).expect (fun v => f (Contract.own p v)) =
      (localMask p (Contract.own p q)).expect f := by
  simp only [fresh, Draw.expect_bind, Draw.expect]
  cases p
  · rfl
  · exact uniform_sub (target q) f

namespace Local
variable {A B : Type} (step : Bool → A → B)

def applyBoth (q : A × A) : B × B := (step false q.1, step true q.2)

def contract : Contract A (A × A) B where
  inputs := Inputs.pair A
  sample q := .pure (applyBoth step q)
  post q o := o = applyBoth step q
  sound _ := rfl

def real (p : Bool) : Port (A × A) (B × B) A B := fun q =>
  let out := applyBoth step q
  .pure (out, Contract.own p q, Contract.own p out)

def plan (_ : Bool) (x : A) : Draw (A × (B → B)) := .pure (x,id)

theorem joint : (contract step).Matches (real step) (plan (B := B)) := fun _ _ _ => rfl

def operator : Operator := (contract step).operator ((contract step).certify (joint step))

theorem secure : Realizes (operator step).protocol (operator step).ideal :=
  (operator step).realization

theorem honest (κ : Nat) (p : Bool) (q : A × A) :
    (∃ o, Returns (contract step).inputs (real step) κ p q o) ∧
    (∀ o, Returns (contract step).inputs (real step) κ p q o → o = applyBoth step q) :=
  (contract step).honest (P := real step) (fun _ _ => rfl) κ p q

/-- A deterministic local transform followed by a second certified call. -/
def thenCall {D U V : Type} (R : Bool → Port (B × B) (D × D) U V) :=
  Sequential.link (fun _ (_ : A) b => b) (real step) R

def thenPlan {D U V : Type} (s : Bool → B → Draw (U × (D → V))) :=
  Sequential.plan (fun _ (_ : A) b => b) (fun p a => .pure (step p a))
    (plan (B := B)) s

theorem then_joint {D U V : Type} {b : Contract B (B × B) D}
    (out : Contract A (A × A) D)
    {R : Bool → Port (B × B) (D × D) U V} {s : Bool → B → Draw (U × (D → V))}
    (h : b.Matches R s) (db : b.inputs = Inputs.pair B) (dc : out.inputs = Inputs.pair A)
    (eq : ∀ q, b.sample (applyBoth step q) = out.sample q) :
    out.Matches (thenCall step R) (thenPlan step s) := by
  refine Sequential.joint out _ _ (joint step) h rfl db dc ?_ ?_
  · intro p q f
    cases p <;> rfl
  · intro q v hv
    change v = applyBoth step q at hv
    subst v
    exact eq q

end Local

/-- Addition, subtraction and public affine combinations use no fresh
randomness. Only rank zero adds the public offset. -/
def affine (a b c : Word) (p : Bool) (v : Shares) : Word :=
  a * v.1 + b * v.2 + (if p then 0 else c)

theorem affine_eq (a b c : Word) (q : TwoInputs) :
    join (Local.applyBoth (affine a b c) q) = a * left q + b * right q + c := by
  simp only [Local.applyBoth, affine, join, left, right, Bool.false_eq_true, ↓reduceIte]
  grind

theorem add_eq (q : TwoInputs) :
    join (Local.applyBoth (affine 1 1 0) q) = left q + right q := by simp [affine_eq]

def subtract (_ : Bool) (v : Shares) : Word := v.1 - v.2

theorem subtract_eq (q : TwoInputs) :
    join (Local.applyBoth subtract q) = left q - right q := by
  simp only [Local.applyBoth, subtract, join, left, right]
  grind

theorem neg_eq (q : Shares) :
    join (Local.applyBoth (fun _ x => -x) q) = -join q := by
  simp only [Local.applyBoth, join]
  grind

theorem scale_eq (a : Word) (q : Shares) :
    join (Local.applyBoth (fun _ x => a * x) q) = a * join q :=
  by simp only [Local.applyBoth, join, BitVec.mul_add]

end CrypTen
