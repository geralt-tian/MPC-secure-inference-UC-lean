import MpcUC.CrypTen.Arithmetic
import MpcUC.CrypTen.Bilinear

/-!
# CrypTen Table 3: local reductions on additive shares

The width and shape are public and all entries share one scale. A vector
denotes one slice along the reduction axis. Each party applies the same
local operation. Its exact result is its output share, with no resampling
or communication. The ideal distribution is a point mass on the pair of
actual results. The arithmetic statements are in the word ring.
-/
set_option autoImplicit false
namespace CrypTen.Reduction
open PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Bilinear (Vec Mat)

/-- Reduce all entries of one slice. An empty slice sums to zero. -/
def sum (w n : Nat) (_ : Bool) (x : Vec w n) : BitVec w := ∑ i, x i

/-- Inclusive prefix sums on one axis. The whole vector is returned at once. -/
def cumsum (w n : Nat) (_ : Bool) (x : Vec w n) : Vec w n :=
  fun i => ∑ j, if j ≤ i then x j else 0

/-- Sum the diagonal of a square matrix. -/
def trace (w n : Nat) (p : Bool) (x : Mat w n n) : BitVec w :=
  sum w n p (fun i => x i i)

variable {w n : Nat}

theorem sum_correct (q : Vec w n × Vec w n) :
    let o := Local.applyBoth (sum w n) q
    o.1 + o.2 = ∑ i, (q.1 i + q.2 i) := by
  simp only [Local.applyBoth, sum, Finset.sum_add_distrib]

theorem cumsum_correct (q : Vec w n × Vec w n) (i : Fin n) :
    let o := Local.applyBoth (cumsum w n) q
    o.1 i + o.2 i = ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), (q.1 j + q.2 j) := by
  simp only [Local.applyBoth, cumsum, Finset.sum_add_distrib, Finset.sum_filter]

theorem trace_correct (q : Mat w n n × Mat w n n) :
    let o := Local.applyBoth (trace w n) q
    o.1 + o.2 = ∑ i, (q.1 i i + q.2 i i) :=
  sum_correct (w := w) (n := n) (fun i => q.1 i i, fun i => q.2 i i)

theorem sum_secure (w n : Nat) :
    Realizes (Local.operator (sum w n)).protocol (Local.operator (sum w n)).ideal :=
  Local.secure _

theorem cumsum_secure (w n : Nat) :
    Realizes (Local.operator (cumsum w n)).protocol (Local.operator (cumsum w n)).ideal :=
  Local.secure _

theorem trace_secure (w n : Nat) :
    Realizes (Local.operator (trace w n)).protocol (Local.operator (trace w n)).ideal :=
  Local.secure _

/-- An honest execution returns a result and every result satisfies the
reconstruction property. This uses the exact local output guarantee. -/
def Completed {A B : Type} (step : Bool → A → B) (κ : Nat) (p : Bool) (q : A × A)
    (ok : B × B → Prop) : Prop :=
  (∃ o, Returns (Local.contract step).inputs (Local.real step) κ p q o) ∧
  (∀ o, Returns (Local.contract step).inputs (Local.real step) κ p q o → ok o)

private theorem completed {A B : Type} (step : Bool → A → B) (κ : Nat) (p : Bool) (q : A × A)
    (ok : B × B → Prop) (h : ok (Local.applyBoth step q)) :
    Completed step κ p q ok := by
  obtain ⟨existsOut, exactOut⟩ := Local.honest step κ p q
  exact ⟨existsOut, fun o ho => (exactOut o ho).symm ▸ h⟩

theorem sum_honest (κ : Nat) (p : Bool) (q : Vec w n × Vec w n) :
    Completed (sum w n) κ p q (fun o => o.1 + o.2 = ∑ i, (q.1 i + q.2 i)) :=
  completed _ _ _ _ _ (sum_correct q)

theorem cumsum_honest (κ : Nat) (p : Bool) (q : Vec w n × Vec w n) :
    Completed (cumsum w n) κ p q (fun o => ∀ i,
      o.1 i + o.2 i = ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), (q.1 j + q.2 j)) :=
  completed _ _ _ _ _ (cumsum_correct q)

theorem trace_honest (κ : Nat) (p : Bool) (q : Mat w n n × Mat w n n) :
    Completed (trace w n) κ p q (fun o => o.1 + o.2 = ∑ i, (q.1 i i + q.2 i i)) :=
  completed _ _ _ _ _ (trace_correct q)

end CrypTen.Reduction
