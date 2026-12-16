import MpcUC.CrypTen.Arithmetic
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Local scatter on additive shares with a public write map

I indexes an ordered collection of writes, J indexes the destination.
For ordinary scatter with distinct destinations, every write succeeds.
To model repeated destinations explicitly we choose a public total order
and take the last writer. The separate scatter-add variant accumulates
all writes modulo 2^w. Both parties must use the same public map and rule.

Widths, the index map and the write order are public. Source and destination
shares have a common scale. Both modes keep the actual deterministic shares.
-/
set_option autoImplicit false
namespace CrypTen.Scatter
open PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

inductive Mode
  | overwrite
  | add

abbrev Input (I J : Type) (w : Nat) := (J → BitVec w) × (I → BitVec w)

variable {I J : Type} {w : Nat} [Fintype I] [DecidableEq J]
variable (f : I → J)

/-- The set of writes reaching destination j is public. -/
def writers (j : J) : Finset I := Finset.univ.filter fun i => f i = j

theorem mem_writers (i : I) (j : J) : i ∈ writers f j ↔ f i = j := by
  simp [writers]

variable [LinearOrder I]

/-- Each party holds a share of both the old destination and the updates. -/
def step (k : Mode) (_ : Bool) (x : Input I J w) (j : J) : BitVec w :=
  match k with
  | .overwrite =>
    if h : (writers f j).Nonempty then x.2 ((writers f j).max' h) else x.1 j
  | .add => x.1 j + ∑ i ∈ writers f j, x.2 i

/-- No write changes either party's share outside the image of f. -/
theorem untouched (k : Mode) (p : Bool) (x : Input I J w) (j : J) (h : ∀ i, f i ≠ j) :
    step f k p x j = x.1 j := by
  have no : writers f j = ∅ := by
    ext i
    simp [mem_writers, h]
  cases k <;> simp [step, no]

/-- A written position gets the value at its last source index. -/
theorem last_writer (p : Bool) (x : Input I J w) (i : I)
    (last : ∀ k, f k = f i → k ≤ i) :
    step f .overwrite p x (f i) = x.2 i := by
  let s := writers f (f i)
  have mem : i ∈ s := (mem_writers f i _).mpr rfl
  have h : s.Nonempty := ⟨i, mem⟩
  have eq : s.max' h = i := le_antisymm
    (s.max'_le h i fun k hk => last k ((mem_writers f k _).mp hk)) (s.le_max' _ mem)
  unfold s at h eq
  simp only [step, dite_eq_left h, eq]

theorem injective_write (inj : Function.Injective f) (p : Bool) (x : Input I J w) (i : I) :
    step f .overwrite p x (f i) = x.2 i :=
  last_writer f p x i (fun _ h => (inj h).le)

/-- Pointwise specification on the reconstructed vectors. The overwrite
case states the unchanged and last-writer properties without referring
to the local choice procedure. -/
def post (k : Mode) (q : Input I J w × Input I J w) (o : (J → BitVec w) × (J → BitVec w)) :
    Prop :=
  let dst := fun j => q.1.1 j + q.2.1 j
  let src := fun i => q.1.2 i + q.2.2 i
  let out := fun j => o.1 j + o.2 j
  match k with
  | .overwrite =>
    (∀ j, (∀ i, f i ≠ j) → out j = dst j) ∧
    (∀ i, (∀ t, f t = f i → t ≤ i) → out (f i) = src i)
  | .add => ∀ j, out j = dst j + ∑ i ∈ writers f j, src i

theorem add_correct (q : Input I J w × Input I J w) (j : J) :
    let o := Local.applyBoth (step f .add) q
    o.1 j + o.2 j = (q.1.1 j + q.2.1 j) +
      ∑ i ∈ writers f j, (q.1.2 i + q.2.2 i) := by
  simp only [Local.applyBoth, step, Finset.sum_add_distrib]
  ac_rfl

theorem correct (k : Mode) (q : Input I J w × Input I J w) :
    post f k q (Local.applyBoth (step f k) q) := by
  cases k with
  | overwrite =>
    constructor
    · intro j h
      exact congrArg₂ (· + ·) (untouched f .overwrite false q.1 j h)
        (untouched f .overwrite true q.2 j h)
    · intro i h
      exact congrArg₂ (· + ·) (last_writer f false q.1 i h) (last_writer f true q.2 i h)
  | add => exact add_correct f q

theorem secure (k : Mode) (w : Nat) :
    Realizes (Local.operator (step (w := w) f k)).protocol
      (Local.operator (step (w := w) f k)).ideal :=
  Local.secure _

theorem honest (k : Mode) (κ : Nat) (p : Bool) (q : Input I J w × Input I J w) :
    (∃ o, Returns (Local.contract (step f k)).inputs (Local.real (step f k)) κ p q o) ∧
    (∀ o, Returns (Local.contract (step f k)).inputs (Local.real (step f k)) κ p q o →
      post f k q o) := by
  obtain ⟨run,out⟩ := Local.honest (step f k) κ p q
  exact ⟨run, fun o h => (out o h).symm ▸ correct f k q⟩

/-- A necessary agreement condition for any overwrite policy. With
positive width, two winners at one position preserve all sharings of
zero exactly when they select the same write. -/
theorem winner_agreement (hw : 0 < w) (j : J) (i k : ↥(writers f j)) :
    (∀ x y : I → BitVec w, (∀ t, x t + y t = 0) → x i + y k = 0) ↔ i = k := by
  constructor
  · intro consistent
    apply Subtype.ext
    by_contra ne
    let x := fun t : I => if t = i.val then (1 : BitVec w) else 0
    have h := consistent x (fun t => -(x t)) (by intro t; simp)
    simp [x, Ne.symm ne, Nat.ne_of_gt hw] at h
  · intro eq x y zero
    subst k
    exact zero i

end CrypTen.Scatter
