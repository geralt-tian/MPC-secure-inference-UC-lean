import MpcUC.CrypTen.Clamp
import MpcUC.CrypTen.Product

/-!
# Shared minimum or maximum over a public nonempty window

The index type may describe a vector or coordinates of a tensor. A list
of public indices, with repetitions allowed, selects one window. Only a
value is returned. The proof gives no argmax, tie-breaking index, or joint
law for a tensor of pooling outputs. A singleton preserves its shares.
Each further public index uses a fresh full-domain comparison and mux.
-/
set_option autoImplicit false
namespace CrypTen.Extrema
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Product (Request Input entry)
open TotalExtremum (choose)

variable (a : Adder) (k : Extremum.Kind) {I : Type} (i : I) (is : List I)

def gate : Product.Gate :=
  ⟨choose k, _, _, TotalExtremum.real a k, TotalExtremum.plan a k, TotalExtremum.joint a k⟩

def operator := Product.operator (gate a k) i is
def real := (Product.fold (gate a k) i is).real

theorem secure : Realizes (operator a k i is).protocol (operator a k i is).ideal :=
  Product.secure (gate a k) i is

def dominates (v x : Word) : Prop :=
  match k with
  | .lower => v.toInt ≤ x.toInt
  | .upper => x.toInt ≤ v.toInt

/-- The value occurs in the window and bounds all entries, including ties. -/
def IsExtremum (q : Request I) (v : Word) : Prop :=
  (∃ j ∈ i :: is, entry q j = v) ∧ ∀ j ∈ i :: is, dominates k v (entry q j)

private theorem trans (v x y : Word) (h : dominates k v x) (g : dominates k x y) :
    dominates k v y := by
  cases k
  · exact le_trans h g
  · exact le_trans g h

private theorem pair (x y : Word) :
    (choose k x y = x ∨ choose k x y = y) ∧
    dominates k (choose k x y) x ∧ dominates k (choose k x y) y := by
  by_cases h : x.toInt < y.toInt
  · cases k <;> simp [choose, dominates, h, h.le]
  · cases k <;> simp [choose, dominates, h, le_of_not_gt h]

private theorem reduce (x : Word) (xs : List Word) :
    let v := xs.foldl (choose k) x
    v ∈ x :: xs ∧ ∀ y ∈ x :: xs, dominates k v y := by
  induction xs generalizing x with
  | nil =>
    simp only [List.foldl_nil, List.mem_singleton]
    exact ⟨trivial, fun _ e => e.symm ▸ (by cases k <;> exact le_rfl : dominates k x x)⟩
  | cons y ys ih =>
    obtain ⟨member, all⟩ := ih (choose k x y)
    obtain ⟨eq,hx,hy⟩ := pair k x y
    have top := all _ List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · rcases List.mem_cons.mp member with e | h
      · rw [e]
        exact eq.imp_right Or.inl
      · exact Or.inr (Or.inr h)
    · intro z h
      rcases h with rfl | rfl | hz
      · exact trans k _ _ _ top hx
      · exact trans k _ _ _ top hy
      · exact all z (List.mem_cons_of_mem _ hz)

theorem reference (q : Request I) :
    IsExtremum k i is q (Product.reference (gate a k) i is q) := by
  obtain ⟨member, all⟩ := reduce k (entry q i) (is.map (entry q))
  refine ⟨List.mem_map.mp (show _ ∈ (i :: is).map (entry q) from member), ?_⟩
  intro j hj
  exact all _ (show entry q j ∈ (i :: is).map (entry q) from List.mem_map.mpr ⟨j,hj,rfl⟩)

theorem honest (κ : Nat) (p : Bool) (q : Request I) :
    (∃ o, Returns (Inputs.pair (Input I)) (real a k i is) κ p q o) ∧
    (∀ o, Returns (Inputs.pair (Input I)) (real a k i is) κ p q o →
      IsExtremum k i is q (join o)) := by
  obtain ⟨ret,correct⟩ := Product.honest (gate a k) i is κ p q
  refine ⟨ret,fun o h => ?_⟩
  rw [correct o h]
  exact reference a k i is q

variable {κ : Nat} {p : Bool} {q : Request I} {o : Shares}

theorem max_signed (h : Returns (Inputs.pair (Input I)) (real a .upper i is) κ p q o) :
    (∃ j ∈ i :: is, entry q j = join o) ∧
    ∀ j ∈ i :: is, (entry q j).toInt ≤ (join o).toInt :=
  (honest a .upper i is κ p q).2 o h

theorem min_signed (h : Returns (Inputs.pair (Input I)) (real a .lower i is) κ p q o) :
    (∃ j ∈ i :: is, entry q j = join o) ∧
    ∀ j ∈ i :: is, (join o).toInt ≤ (entry q j).toInt :=
  (honest a .lower i is κ p q).2 o h

end CrypTen.Extrema
