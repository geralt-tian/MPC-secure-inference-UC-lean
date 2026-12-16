import MpcUC.CrypTen.Arithmetic

/-!
# Tensor moves with public indices

An output position either reads a source position or takes a public
constant, contributed exactly once. The index types can be products
(for axes) or sums (for separate source tensors). Shapes and maps are
public parameters. Repeated reads keep the same local share.
-/
set_option autoImplicit false
namespace CrypTen.Layout
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

variable {I J : Type} {w : Nat}

/-- The left injection reads an input and the right injection pads. -/
abbrev Pattern (I J : Type) (w : Nat) := J → I ⊕ BitVec w
abbrev Tensor (I : Type) (w : Nat) := I → BitVec w

def read (x : Tensor I w) : I ⊕ BitVec w → BitVec w
  | .inl i => x i
  | .inr c => c

def step (r : Pattern I J w) (p : Bool) (x : Tensor I w) (j : J) : BitVec w :=
  match r j with
  | .inl i => x i
  | .inr c => if p then 0 else c

def combine (v : Tensor I w × Tensor I w) : Tensor I w := fun i => v.1 i + v.2 i

variable (r : Pattern I J w)

theorem correct (q : Tensor I w × Tensor I w) (j : J) :
    combine (Local.applyBoth (step r) q) j = read (combine q) (r j) := by
  cases h : r j <;> simp [combine, Local.applyBoth, step, h, read]

theorem secure :
    Realizes (Local.operator (step r)).protocol (Local.operator (step r)).ideal :=
  Local.secure (step r)

theorem honest (κ : Nat) (p : Bool) (q : Tensor I w × Tensor I w) :
    (∃ o, Returns (Local.contract (step r)).inputs (Local.real (step r)) κ p q o) ∧
    (∀ o, Returns (Local.contract (step r)).inputs (Local.real (step r)) κ p q o →
      ∀ j, combine o j = read (combine q) (r j)) := by
  obtain ⟨h,runs⟩ := Local.honest (step r) κ p q
  exact ⟨h,fun o ret => (runs o ret).symm ▸ correct r q⟩

def gather (g : J → I) : Pattern I J w := fun j => .inl (g j)

theorem gather_eq (g : J → I) (q : Tensor I w × Tensor I w) (j : J) :
    combine (Local.applyBoth (step (gather g)) q) j = combine q (g j) :=
  correct (gather g) q j

theorem transpose_eq (q : Tensor (I × J) w × Tensor (I × J) w) (i : I) (j : J) :
    combine (Local.applyBoth (step (gather Prod.swap)) q) (j,i) = combine q (i,j) :=
  gather_eq Prod.swap q (j,i)

theorem repeated (g : J → I) (p : Bool) (x : Tensor I w) {a b : J} (eq : g a = g b) :
    step (gather g) p x a = step (gather g) p x b := congrArg x eq

end CrypTen.Layout
