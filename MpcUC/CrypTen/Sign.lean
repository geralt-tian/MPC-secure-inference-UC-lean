import MpcUC.CrypTen.Activation
import MpcUC.Weighted

/-!
# CrypTen signed selector, Supplement A.1.4

The formula 2[x > 0] − 1 returns −1 at zero. The literal comparison
negates the input word, which overflows at the signed minimum. An alternate
circuit first applies the nonnegative-selector ReLU, making negation safe.

Local doubling fixes the parity of both output shares. The staged ideal
service preserves this distribution. Given the local output the simulator
uses a fair coin for the lost high bit of the local comparison share.
It keeps the entire local comparison record and needs no extra disclosure.

The separate Refreshed variant consumes one additional fresh ideal sharing
of −1 per call and returns full-width fresh additive shares.
-/
set_option autoImplicit false
namespace CrypTen.Sign
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract

/-- The comparison produces a fresh additive split of a scale-one indicator. -/
structure Test where
  E : Type
  T : Type
  value : Shares → Word
  real : Bool → Port Shares Shares E T
  plan : Bool → Word → Draw (E × (Word → T))
  joint : (fresh value).Matches real plan

def strict (a : Adder) : Test :=
  ⟨_, _, fun q => Activation.test .strict (join q),
    Activation.testReal a .strict, Activation.testPlan a .strict, Activation.test_joint a .strict⟩

def positive (q : Shares) : Word := Logic.indicator (decide (0 < (join q).toInt))

private theorem positive_relu (x : Word) :
    Activation.test .strict (Logic.relu x) = Logic.indicator (decide (0 < x.toInt)) := by
  have h : Logic.relu x ≠ BitVec.intMin 64 := by
    intro e
    have hx := Logic.relu_signed x
    rw [e] at hx
    change -9223372036854775808 = _ at hx
    omega
  change Logic.indicator (Logic.top (-Logic.relu x)) = _
  rw [Logic.top_negative, BitVec.toInt_neg_of_ne_intMin h, Logic.relu_signed]
  have eq : -max 0 x.toInt < 0 ↔ 0 < x.toInt := by omega
  simp only [eq]

private def pass (_ : Bool) (_ b : Word) := b

/-- Two comparison calls and a Beaver multiplication. The second comparison
negates a nonnegative word, so the result is correct even at intMin. -/
def total (a : Adder) : Test where
  E := Word
  T := _
  value := positive
  real := Sequential.link pass (Activation.real a .relu) (strict a).real
  plan := Sequential.plan pass localMask (Activation.plan a .relu) (strict a).plan
  joint := by
    refine Sequential.joint _ pass localMask (Activation.joint a .relu) (strict a).joint
      rfl rfl rfl (marginal _) ?_
    intro q v hv
    change join v = Logic.relu (join q) at hv
    have eq : (strict a).value (Sequential.wire pass q v) = positive q := by
      change Activation.test .strict (join v) = _
      rw [hv]
      exact positive_relu (join q)
    simp only [fresh, eq]

def offset (p : Bool) : Word := if p then 0 else 1

def step (p : Bool) (b : Word) : Word := 2 * b - offset p

def output (v : Shares) : Shares := Local.applyBoth step v

theorem reconstruct (v : Shares) : join (output v) = 2 * join v - 1 := by
  change 2 * v.1 - 1 + (2 * v.2 - 0) = 2 * (v.1 + v.2) - 1
  grind

def half : Word := 9223372036854775808

private theorem plus_zero (m : Word) : m + 0 = m := by grind

private theorem twice (m : Word) : m + half + half = m := by
  rw [BitVec.add_assoc, show half + half = 0 by decide, plus_zero]

def recover (p : Bool) (o : Word) := BitVec.ofNat 64 ((o + offset p).toNat / 2)

private theorem recovered (p : Bool) (b : Word) :
    recover p (step p b) = b ∨ recover p (step p b) = b + half := by
  rw [recover, step, BitVec.sub_add_cancel, BitVec.toNat_eq, BitVec.toNat_eq,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add]
  have hb := b.isLt
  change ((2 * b.toNat % 18446744073709551616) / 2) % 18446744073709551616 = b.toNat ∨
    ((2 * b.toNat % 18446744073709551616) / 2) % 18446744073709551616 =
      (b.toNat + 9223372036854775808) % 18446744073709551616
  omega

private theorem average {α : Type} (d : Draw α) (f g : α → Rat) :
    d.expect (fun x => (f x + g x) / 2) = (d.expect f + d.expect g) / 2 := by
  induction d with
  | pure _ => rfl
  | coin _ _ l r => simp only [Draw.expect, l, r]; grind

private theorem flipped (x m : Word) :
    output (m+half, x-(m+half)) = output (m,x-m) := by
  have h : (2 : Word) * half = 0 := by decide
  simp only [output, Local.applyBoth, step, BitVec.mul_add, BitVec.mul_sub, h, plus_zero]

private theorem own_flip (p : Bool) (x m : Word) :
    own p (m+half, x-(m+half)) = own p (m,x-m) + half := by
  cases p
  · rfl
  · change x - (m + half) = x - m + half
    have h := twice (x-m)
    grind

private theorem own_step (p : Bool) (v : Shares) :
    own p (output v) = step p (own p v) := by cases p <;> rfl

/-- Given either output, recover the corresponding comparison share.
The unseen bit is fair even when tested jointly with both outputs. -/
theorem conditional (p : Bool) (x : Word) (f : Shares → Word → Rat) :
    (uniform 64).expect (fun m => f (output (m,x-m)) (own p (m,x-m))) =
    (uniform 64).expect (fun m =>
      let o := output (m,x-m)
      let b := recover p (own p o)
      (f o b + f o (b+half)) / 2) := by
  let g (m : Word) := f (output (m,x-m)) (own p (m,x-m))
  trans (uniform 64).expect (fun m => (g m + g (m + half)) / 2)
  · rw [average _ g (fun m => g (m + half)), uniform_add half g]
    change (uniform 64).expect g = _
    grind
  · apply Draw.congr
    intro m
    simp only [g, flipped, own_flip, own_step]
    rcases recovered p (own p (m,x-m)) with h|h
    · rw [h]
    · rw [h, twice, add_comm]

variable (t : Test)

def target (q : Shares) : Word := 2 * t.value q - 1

def contract : Contract Word Shares Word where
  inputs := Inputs.pair Word
  sample q := (uniform 64).bind fun m => .pure (output (m,t.value q - m))
  post q o := join o = target t q
  sound := by
    intro q
    simp only [Draw.all_bind, Draw.All, reconstruct, target]
    generalize uniform 64 = d
    induction d with
    | pure m =>
      change 2 * (m + (t.value q - m)) - 1 = _
      rw [BitVec.add_comm m _, BitVec.sub_add_cancel]
    | coin _ _ l r => exact ⟨l,r⟩

def real (p : Bool) : Port Shares Shares t.E (t.T × Word × Word) := fun q =>
  (t.real p q).bind fun z =>
    let o := output z.1
    .pure (o, z.2.1, z.2.2, own p z.1, own p o)

def plan (p : Bool) (i : Word) :=
  B2A.fair.bind fun high =>
  (t.plan p i).bind fun z =>
    .pure (z.1, fun o =>
      let b := recover p o + (if high then half else 0)
      (z.2 b, b, o))

theorem joint : (contract t).Matches (real t) (plan t) := by
  intro p q f
  let score := fun (o : Shares) (b : Word) =>
    (t.plan p (own p q)).expect fun z => f (o, z.1, z.2 b, b, own p o)
  simp only [real, Draw.expect_bind, Draw.expect]
  rw [t.joint p q]
  have h := conditional p (t.value q) score
  simp only [fresh, contract, plan, Draw.expect_bind, B2A.fair, Draw.expect, Bool.false_eq_true, ↓reduceIte, plus_zero]
  exact h

theorem certified : Certified (contract t).spec (real t) :=
  (contract t).certify (joint t)

def operator : Operator := (contract t).operator (certified t)

theorem secure : Realizes (operator t).protocol (operator t).ideal :=
  (operator t).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns (contract t).inputs (real t) κ p q o) ∧
    (∀ o, Returns (contract t).inputs (real t) κ p q o → join o = target t q) :=
  (contract t).honest (certified t).correct κ p q

/-- The observed pair has the target split using an odd first mask. -/
theorem distribution (p : Bool) (q : Shares) (f : Shares → Rat) :
    (real t p q).expect (fun z => f z.1) =
      (uniform 64).expect (fun m => f (2*m-1, target t q - (2*m-1))) := by
  rw [((certified t).refines p).sameOutput q f]
  simp only [Contract.spec, Spec.ofShares, contract, Draw.expect_bind, Draw.expect]
  apply Draw.congr
  intro m
  have h : output (m, t.value q - m) = (2*m-1, target t q - (2*m-1)) := by
    refine Prod.ext rfl ?_
    change 2 * (t.value q - m) - 0 = 2 * t.value q - 1 - (2*m-1)
    rw [BitVec.mul_sub]
    grind
  rw [h]

private theorem formula (q : Shares) :
    (2 * positive q - 1).toInt = if 0 < (join q).toInt then 1 else -1 := by
  unfold positive Logic.indicator B2A.bit
  split <;> rename_i h
  · rw [ite_eq_left (of_decide_eq_true h)]
    decide +kernel
  · rw [ite_eq_right (fun k => h (decide_eq_true k))]
    decide +kernel

theorem strict_eq (a : Adder) (q : Shares) (safe : join q ≠ BitVec.intMin 64) :
    (strict a).value q = positive q := by
  change Logic.indicator (Logic.top (-join q)) = positive q
  rw [Logic.top_negative, BitVec.toInt_neg_of_ne_intMin safe]
  simp only [positive, neg_neg_iff_pos]

variable {κ : Nat} {p : Bool} {q o : Shares}

theorem strict_signed (a : Adder)
    (h : Returns (contract (strict a)).inputs (real (strict a)) κ p q o)
    (safe : join q ≠ BitVec.intMin 64) :
    (join o).toInt = if 0 < (join q).toInt then 1 else -1 := by
  rw [(honest (strict a) κ p q).2 o h, target, strict_eq a q safe]
  exact formula q

theorem total_signed (a : Adder)
    (h : Returns (contract (total a)).inputs (real (total a)) κ p q o) :
    (join o).toInt = if 0 < (join q).toInt then 1 else -1 := by
  rw [(honest (total a) κ p q).2 o h]
  exact formula q

theorem endpoints (a : Adder) :
    (target (strict a) (0,0)).toInt = -1 ∧
    (target (total a) (0,0)).toInt = -1 ∧
    (target (strict a) (BitVec.intMin 64, 0)).toInt = 1 ∧
    (target (total a) (BitVec.intMin 64, 0)).toInt = -1 := by
  change (2 * Activation.test .strict 0 - 1).toInt = -1 ∧
    (2 * positive (0,0) - 1).toInt = -1 ∧
    (2 * Activation.test .strict (BitVec.intMin 64) - 1).toInt = 1 ∧
    (2 * positive (BitVec.intMin 64,0) - 1).toInt = -1
  decide +kernel

/-- Party zero receives an odd word, party one receives an even word. -/
theorem parity (v : Shares) :
    (output v).1.toNat % 2 = 1 ∧ (output v).2.toNat % 2 = 0 := by
  change (2 * v.1 - 1).toNat % 2 = 1 ∧ (2 * v.2 - 0).toNat % 2 = 0
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_mul]
  norm_num

private def evenScore (x : Word) : Rat := if x.toNat % 2 = 0 then 1 else 0

private theorem even_fair : (uniform 64).expect evenScore = 1 / 2 := by
  have h := average (uniform 64) evenScore (fun m => evenScore (m+1))
  have flip (m : Word) : (evenScore m + evenScore (m+1)) / 2 = 1 / 2 := by
    unfold evenScore
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 by decide]
    split <;> split <;> first | decide +kernel | omega
  rw [uniform_add 1 evenScore] at h
  simp only [flip, Draw.expect_const] at h
  grind

/-- No choice of target can make the unrefreshed shares uniform additive
shares. A caller requiring full-width fresh shares needs a separate step. -/
theorem fresh_rejected (v : Shares → Word) :
    ¬ Certified (fresh v).spec (real t) := by
  intro c
  have law := ((certified t).refines false).sameOutput.symm.trans (c.refines false).sameOutput
  have h := law (0,0) (fun o => evenScore o.1)
  have zero (b : Shares) : evenScore (output b).1 = 0 := by
    simp [evenScore, (parity b).1]
  simp only [Contract.spec, Spec.ofShares, contract, fresh, Draw.expect_bind, Draw.expect,
    zero, Draw.expect_const, even_fair] at h
  exact (by decide +kernel : (0:Rat) ≠ 1 / 2) h

namespace Refreshed

/-- An independent ideal additive split of −1. The local pad is visible
at completion, together with the comparison record. -/
def minusOne : WordGate Word 64 where
  View := Word
  value _ := -1
  run p _ := (uniform 64).bind fun m =>
    let z : Shares := (m,-1-m)
    .pure (z, own p z)
  sim _ _ := .pure id
  law := by
    intro p q f
    simp only [Draw.expect_bind, Draw.expect]
    rfl

def comparison : WordGate Word 64 where
  View := t.E × t.T × Word
  value := t.value
  run p q := (t.real p q).bind fun z => .pure (z.1,z.2.1,z.2.2,own p z.1)
  sim p i := (t.plan p i).bind fun z => .pure (fun b => (z.1,z.2 b,b))
  law := by
    intro p q f
    simp only [Draw.expect_bind, Draw.expect]
    rw [t.joint p q]
    simp only [fresh, Draw.expect_bind, Draw.expect]
    rfl

def gate := minusOne.weighted (comparison t) 2

theorem joint : (fresh (target t)).Matches (gate t).real (gate t).plan := by
  apply WordGate.joint
  intro q
  change -1 + 2 * t.value q = 2 * t.value q - 1
  grind

theorem certified : Certified (fresh (target t)).spec (gate t).real :=
  (fresh (target t)).certify (joint t)

def operator : Operator := (fresh (target t)).operator (certified t)

theorem secure : Realizes (operator t).protocol (operator t).ideal :=
  (operator t).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns (fresh (target t)).inputs (gate t).real κ p q o) ∧
    (∀ o, Returns (fresh (target t)).inputs (gate t).real κ p q o → join o = target t q) :=
  (fresh (target t)).honest (certified t).correct κ p q

theorem total_signed (a : Adder)
    (h : Returns (fresh (target (total a))).inputs (gate (total a)).real κ p q o) :
    (join o).toInt = if 0 < (join q).toInt then 1 else -1 := by
  rw [(honest (total a) κ p q).2 o h]
  exact formula q

theorem strict_signed (a : Adder)
    (h : Returns (fresh (target (strict a))).inputs (gate (strict a)).real κ p q o)
    (safe : join q ≠ BitVec.intMin 64) :
    (join o).toInt = if 0 < (join q).toInt then 1 else -1 := by
  rw [(honest (strict a) κ p q).2 o h, target, strict_eq a q safe]
  exact formula q

end Refreshed

end CrypTen.Sign
