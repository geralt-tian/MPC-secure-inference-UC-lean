import MpcUC.Uniform
import MpcUC.Context

/-!
Perfectly masked ideal calls. A transcript is a product of word shares.
Every coordinate is shared with fresh, independent coins. The final local
addition can depend on a linear projection of the prior replies.
-/
set_option autoImplicit false
namespace PortUC
open Draw

class Pads (R : Type) where
  draw : Draw R
  other : R → R → R
  invariant : ∀ (x : R) (f : R → Rat),
    draw.expect (fun r => f (other x r)) = draw.expect f

instance wordPads (w : Nat) : Pads (BitVec w) where
  draw := uniform w
  other x r := x - r
  invariant := uniform_sub

open Pads

instance productPads {R S : Type} [Pads R] [Pads S] : Pads (R × S) where
  draw := (draw (R := R)).bind fun x => (draw (R := S)).bind fun y => .pure (x,y)
  other x r := (other x.1 r.1, other x.2 r.2)
  invariant := by
    intro x f
    simp only [Draw.expect_bind, Draw.expect]
    rw [← invariant x.1 (fun a => (draw (R := S)).expect fun b => f (a,b))]
    apply Draw.congr
    exact fun r => invariant x.2 (fun b => f (other x.1 r, b))

namespace Shared

abbrev Pair (w : Nat) := BitVec w × BitVec w

variable {Q L R : Type} {w : Nat} [Pads R]

def atSide {X : Type} (p : Bool) (a b : X) : X := if p then b else a

/-- A plan computes the true replies of ideal arithmetic gates, then a last
word c. It may also sample an explicitly specified rounding distribution. -/
structure Plan (Q L R : Type) [Pads R] (w : Nat) where
  input : Bool → Q → L
  values : Q → Draw (R × BitVec w)
  offset : R → BitVec w
  linear : ∀ t r, offset r + offset (other t r) = offset t
  post : Q → Pair w → Prop
  valid : ∀ q, (values q).All fun z => ∀ m : BitVec w,
    post q (m, (z.2 + offset z.1) - m)

variable (a : Plan Q L R w)

def sample (q : Q) : Draw (Pair w) :=
  (a.values q).bind fun z => (uniform w).bind fun m =>
    .pure (m, z.2 + a.offset z.1 - m)

def spec : Spec Q (Pair w) L (BitVec w) :=
  Spec.ofShares (sample a) a.post (by
    intro q
    simp only [sample, Draw.all_bind, Draw.All]
    have h := a.valid q
    suffices ∀ d : Draw (R × BitVec w),
        d.All (fun z => ∀ m, a.post q (m, z.2 + a.offset z.1 - m)) →
        d.All (fun z => (uniform w).All fun m => a.post q (m, z.2 + a.offset z.1 - m)) from
      this _ h
    intro d
    induction d with
    | pure x =>
      intro hx
      change ∀ m, a.post q (m, x.2 + a.offset x.1 - m) at hx
      simp only [Draw.All]
      generalize uniform w = coins
      induction coins with
      | pure m => exact hx m
      | coin _ _ l r => exact ⟨l,r⟩
    | coin _ _ l r => exact fun h => ⟨l h.1, r h.2⟩)
    a.input (fun p o => atSide p o.1 o.2) (fun _ x o => (x,o))

/-- Each party sees its own input and all of its own intermediate replies.
At delivery it sees its final gate reply and its locally computed output. -/
def real (p : Bool) : Port Q (Pair w) (L × R) (Pair w) := fun q =>
  (a.values q).bind fun z => (draw (R := R)).bind fun r => (uniform w).bind fun s =>
    let t := other z.1 r
    let x := s + a.offset r
    let y := (z.2 - s) + a.offset t
    .pure ((x,y), (a.input p q, atSide p r t), atSide p s (z.2-s), atSide p x y)

def ideal (p : Bool) : Port Q (Pair w) (L × BitVec w) Unit := fun q =>
  (sample a q).bind fun o => .pure (o, (a.input p q, atSide p o.1 o.2), ())

def simulate (l : L × BitVec w) : Draw ((L × R) × Pair w) :=
  draw.bind fun r => .pure ((l.1,r), l.2 - a.offset r, l.2)

private theorem balance (c s : BitVec w) (t r : R) :
    (c - s) + a.offset (other t r) = c + a.offset t - (s + a.offset r) := by
  have eq : ((c - s) + a.offset (other t r)) + (s + a.offset r) = c + a.offset t := by
    rw [← a.linear t r, ← BitVec.add_assoc, BitVec.add_assoc (c-s), BitVec.add_comm _ s,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
    ac_rfl
  exact (BitVec.add_sub_cancel _ _).symm.trans (congrArg (fun v => v - (s + a.offset r)) eq)

theorem joint (p : Bool) : LocalLaw (real a p) (ideal a p) (simulate a) := by
  intro q f
  simp only [real, ideal, simulate, sample, Draw.expect_bind, Draw.expect]
  apply Draw.congr
  intro z
  let score := fun (v : R) (m : BitVec w) =>
    let y := z.2 + a.offset z.1 - m
    let o := atSide p m y
    f ((m,y), (a.input p q, v), o - a.offset v, o)
  have reindex (r : R) :
      (uniform w).expect (fun s =>
        f ((s + a.offset r, z.2 - s + a.offset (other z.1 r)),
          (a.input p q, atSide p r (other z.1 r)), atSide p s (z.2 - s),
          atSide p (s + a.offset r) (z.2 - s + a.offset (other z.1 r)))) =
      (uniform w).expect (score (atSide p r (other z.1 r))) := by
    rw [← uniform_add (a.offset r) (score _)]
    apply Draw.congr
    intro s
    dsimp only [score]
    rw [← balance]
    cases p <;> simp [atSide, BitVec.add_sub_cancel]
  simp only [reindex]
  have swap := Draw.exchange (draw (R := R)) (uniform w) score
  refine Eq.trans ?_ swap
  cases p
  · rfl
  · exact invariant z.1 (fun v => (uniform w).expect (score v))

def plan (x : L) : Draw ((L × R) × (BitVec w → Pair w)) :=
  draw.bind fun r => .pure ((x,r),fun o => (o - a.offset r,o))

theorem accepted : Certified (spec a) (real a) := by
  constructor
  intro p
  have causal : SplitLaw (simulate a) id (plan a) := by
    intro l f
    simp only [simulate, plan, id, Draw.expect_bind, Draw.expect]
  have h := (joint a p).delay causal
  have eq : delay (ideal a p) id = (spec a).ideal p := by
    funext q
    simp only [delay, ideal, spec, Spec.ofShares]
    generalize sample a q = d
    induction d with
    | pure x => rfl
    | coin _ _ l r => simp only [Draw.bind] at *; rw [l,r]
  exact eq ▸ h

end Shared
end PortUC
