import MpcUC.CrypTen.Beaver

/-!
# Timing of Beaver triple shares

The standard contract delays local output disclosure until finish. To see why
the timing of preprocessing matters, consider revealing just the local
triple and the locally computed outgoing messages at start. For rank one,
two even mask shares imply the low bit of the product share is already
known. The ideal late-output service keeps that bit uniformly random until
finish. This concerns output timing, without implying plaintext disclosure.
-/
set_option autoImplicit false
namespace CrypTen.Beaver
open PortUC PortUC.Bridge PortUC.Bridge.Staged
variable {w : Nat}

structure Prefix (w : Nat) where
  input : Pair w
  ab : Pair w
  c : BitVec w
  sent : Pair w

structure Suffix (w : Nat) where
  received : Pair w
  revealed : Pair w
  output : BitVec w

def splitView (i : Pair w) (v : Late w) : Prefix w × Suffix w :=
  (⟨i,v.ab,v.c,v.sent⟩, ⟨v.received,v.revealed,v.output⟩)

/-- The local triple share is now available at the first activation, before
opening the batch. Keep the same coins, messages and outputs. -/
def early (w : Nat) (p : Bool) : Port (Request w) (Pair w) (Prefix w) (Suffix w) := fun q =>
  (real w p q).bind fun z => .pure (z.1, splitView z.2.1 z.2.2)

theorem early_same (w : Nat) (p : Bool) : SameOutput (early w p) ((contract w).spec.ideal p) := by
  refine SameOutput.trans (F := real w p) ?_ ((certified w).refines p).sameOutput
  intro q f
  simp only [early, Draw.expect_bind, Draw.expect]

namespace Timing

private theorem sum_const {α : Type} (d : Draw α) (f g : α → Rat) (r : Rat)
    (h : ∀ x, f x + g x = r) : d.expect f + d.expect g = r := by
  induction d with
  | pure x => exact h x
  | coin l r hl hr => simp only [Draw.expect]; grind

private theorem lowCases (x : BitVec 1) : x = 0 ∨ x = 1 := by
  rw [BitVec.toNat_eq, BitVec.toNat_eq]
  have hx := x.isLt
  change x.toNat = 0 ∨ x.toNat = 1
  omega

private theorem low_fair (w : Nat) (f : BitVec 1 → Rat) :
    (uniform (w+1)).expect (fun x => f (x.setWidth 1)) = (f 0 + f 1) / 2 := by
  let g := fun x : BitVec (w+1) => f (x.setWidth 1)
  have h := sum_const (uniform (w+1)) g (fun x => g (x+1)) (f 0 + f 1) (by
    intro x
    simp only [g, BitVec.setWidth_add _ _ (show 1 ≤ w+1 by omega),
      show (1 : BitVec (w+1)).setWidth 1 = 1 by simp]
    rcases lowCases (x.setWidth 1) with e|e
    · rw [e]; rfl
    · rw [e]; exact add_comm _ _)
  rw [uniform_add 1 g] at h
  change (uniform (w+1)).expect g = _
  grind

/-- If a₁ and b₁ are even, rank one's output has the same parity as c₁.
Give a point for a match and subtract a point for a mismatch. -/
def score (e : Option (Prefix w)) (bit : BitVec 1) : Rat :=
  match e with
  | none => 0
  | some v =>
    if v.ab.1.setWidth 1 = 0 ∧ v.ab.2.setWidth 1 = 0 then
      if v.c.setWidth 1 = bit then 1 else -1
    else 0

def event (z : Pair w × Option (Prefix w) × Option (Suffix w)) : Rat :=
  score z.2.1 (z.1.2.setWidth 1)

private theorem score_fair (e : Option (Prefix (w+1))) :
    (uniform (w+1)).expect (fun y => score e (y.setWidth 1)) = 0 := by
  rw [low_fair w (score e)]
  cases e with
  | none => exact (by decide +kernel : ((0:Rat)+0)/2 = 0)
  | some v =>
    simp only [score]
    split
    · rcases lowCases (v.c.setWidth 1) with h|h <;> rw [h] <;> decide +kernel
    · decide +kernel

def evenPair (u : Pair w) : Rat :=
  if u.1.setWidth 1 = 0 ∧ u.2.setWidth 1 = 0 then 1 else 0

private theorem real_event (q : Request (w+1)) (k : Coins (w+1)) (c : BitVec (w+1)) :
    event (outputs q k c, some (splitView q.2 (view true q k c)).1,
      some (splitView q.2 (view true q k c)).2) = evenPair (masks k).2 := by
  simp only [event, score, splitView, view, record, Contract.own, outputs,
    ↓reduceIte, evenPair]
  split
  · rename_i h
    simp [correction, BitVec.setWidth_add _ _ (show 1 ≤ w+1 by omega),
      BitVec.setWidth_mul _ _ (show 1 ≤ w+1 by omega),h.1,h.2]
  · rfl

theorem real_score (q : Request (w+1)) :
    (early (w+1) true q).expect (fun z => event (z.1, some z.2.1, some z.2.2)) = 1/4 := by
  simp only [early, real, Contract.own, ↓reduceIte, Draw.expect_bind, Draw.expect,
    real_event, Draw.expect_const]
  refine Eq.trans (reindex_uniform true q (fun k => evenPair k.2)) ?_
  simp only [coins, Draw.expect_bind, Draw.expect, pairs, evenPair]
  let f := fun a b : BitVec 1 => if a = 0 ∧ b = 0 then (1 : Rat) else 0
  change (uniform (w+1)).expect (fun _ => (uniform (w+1)).expect fun _ =>
    (uniform (w+1)).expect fun a => (uniform (w+1)).expect fun b =>
      f (a.setWidth 1) (b.setWidth 1)) = 1/4
  rw [Draw.expect_const, Draw.expect_const]
  rw [low_fair w (fun a => (uniform (w+1)).expect fun b => f a (b.setWidth 1)),
    low_fair w (f 0),low_fair w (f 1)]
  unfold f
  decide +kernel

/-- No certificate for the original late-output contract can expose triple
shares before opening. This is a timing distinction for every positive word
width, including 64. The score concerns the timing of a local output share. -/
theorem early_rejected (w : Nat) : ¬ Certified (contract (w+1)).spec (early (w+1)) := by
  intro cert
  obtain ⟨sim, law⟩ := (cert.refines true).extract_staged
  let q : Request (w+1) := ((0,0),(0,0))
  have h := law q event
  rw [real_score] at h
  simp only [contract, Contract.spec, Spec.ofShares, sample, fresh, event, Contract.own,
    ↓reduceIte, Draw.expect_bind, Draw.expect, Draw.expect_const] at h
  have zero : (1:Rat)/4 = 0 := by
    refine h.trans ?_
    rw [Draw.exchange]
    refine Eq.trans ?_ ((sim q.2).expect_const 0)
    apply Draw.congr
    intro v
    exact (uniform_sub (target q) (fun y => score v.1 (y.setWidth 1))).trans (score_fair v.1)
  exact (by decide +kernel : (1:Rat)/4 ≠ 0) zero

end Timing
end CrypTen.Beaver
