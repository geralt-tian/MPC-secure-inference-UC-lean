import MpcUC.CrypTen.Compare

/-!
# Derived CrypTen comparisons (Supplement A.1.4)

gt, ge and le need one comparison. eq and ne combine two independent
comparisons, retaining both local transcripts in the staged record.
The universal contract returns a fresh sharing of the ring expression.
The signed theorem states exactly which subtraction each test uses.
For equality, even an overflowing subtraction can be harmless. The
exceptional modular difference is the minimum signed word.
-/
set_option autoImplicit false
namespace CrypTen.Relations
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract

inductive Kind where
  | gt
  | ge
  | le
  | eq
  | ne
  deriving DecidableEq, Repr

variable (a : Adder) (k : Kind)

def dual : Bool := match k with
  | .eq | .ne => true
  | _ => false

def complement : Bool := match k with
  | .ge | .le | .eq => true
  | _ => false

abbrev Transcript (a : Adder) :=
  Sequential.Record Word Shares Word Word
    (Sequential.Record Word a.E a.T Bool (B2A.Late 64))

namespace First

/-- The first call is absent for unary transformations of a single
comparison. Its place in the local sum is then filled by a public zero. -/
def target (q : TwoInputs) : Word := if dual k then Compare.target q else 0

def contract : Contract Shares TwoInputs Word where
  inputs := Inputs.pair Shares
  sample q := if dual k then Compare.contract.sample q else .pure (0,0)
  post q o := join o = target k q
  sound := by
    intro q
    unfold target
    split
    · exact Compare.contract.sound q
    · rfl

def real (p : Bool) : Port TwoInputs Shares Shares (Option (Transcript a)) := fun q =>
  if dual k then
    (Compare.real a p q).bind fun z => .pure (z.1, z.2.1, some z.2.2)
  else .pure ((0,0), own p q, none)

def plan (p : Bool) (x : Shares) : Draw (Shares × (Word → Option (Transcript a))) :=
  if dual k then
    (Compare.plan a p x).bind fun z => .pure (z.1, fun y => some (z.2 y))
  else .pure (x,fun _ => none)

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  intro p q f
  unfold real plan
  have h : (contract k).inputs.localInput p q = own p q := rfl
  rw [h]
  cases e : dual k
  · simp only [contract, e, Bool.false_eq_true, ↓reduceIte, Draw.expect]
  · simp only [↓reduceIte, Draw.expect_bind, Draw.expect]
    rw [Compare.joint a p q]
    simp only [contract, e, ↓reduceIte]
    rfl

def mask (_ : Bool) (_ : Shares) : Draw Word :=
  if dual k then uniform 64 else .pure 0

theorem local_law (p : Bool) (q : TwoInputs) (f : Word → Rat) :
    ((contract k).sample q).expect (fun v => f (own p v)) = (mask k p (own p q)).expect f := by
  simp only [contract, mask]
  split
  · exact marginal Compare.target p q f
  · cases p <;> rfl

end First

/-- The second call uses [x < y] for ge and [y < x] otherwise. The
additional word in each input is the local first-stage result. -/
abbrev Input := Shares × Word
abbrev Request := Input × Input

def order (x : Shares) : Shares := if k = .ge then x else x.swap
def input (q : Request) : TwoInputs := (order k q.1.1, order k q.2.1)

def combine (p : Bool) (b c : Word) : Word :=
  if complement k then (if p then 0 else 1) - (c + b) else c + b

def recover (p : Bool) (b o : Word) : Word :=
  (if complement k then (if p then 0 else 1) - o else o) - b

theorem inverse (p : Bool) (b c : Word) :
    recover k p b (combine k p b c) = c := by
  unfold recover combine
  split <;> grind

namespace Second

def target (q : Request) : Word :=
  combine k false (q.1.2 + q.2.2) (Compare.target (input k q))

def output (q : Request) (z : Shares) : Shares :=
  (combine k false q.1.2 z.1, combine k true q.2.2 z.2)

def contract := fresh (target k)

def real (p : Bool) : Port Request Shares Input (Shares × Transcript a × Word) := fun q =>
  (Compare.real a p (input k q)).bind fun z =>
    .pure (output k q z.1, own p q, z.2.1, z.2.2, own p z.1)

def plan (p : Bool) (x : Input) :=
  (Compare.plan a p (order k x.1)).bind fun u => Draw.pure (x, fun o =>
    let c := recover k p x.2 o
    (u.1, u.2 c, c))

theorem output_law (q : Request) (f : Shares → Rat) :
    (Compare.contract.sample (input k q)).expect (fun v => f (output k q v)) =
      ((contract k).sample q).expect f := by
  have other (r : Word) :
      combine k true q.2.2 (Compare.target (input k q) - r) =
        target k q - combine k false q.1.2 r := by
    simp only [target, combine, Bool.false_eq_true, ↓reduceIte]
    split <;> grind
  simp only [Compare.contract, contract, fresh, Draw.expect_bind, Draw.expect, output, other]
  let g (r : Word) := f (r, target k q - r)
  change (uniform 64).expect (fun r => g (combine k false q.1.2 r)) = (uniform 64).expect g
  simp only [combine, Bool.false_eq_true, ↓reduceIte]
  cases complement k
  · exact uniform_add q.1.2 g
  · exact (uniform_add q.1.2 (fun t => g (1-t))).trans (uniform_sub 1 g)

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  intro p q f
  have undo (v : Shares) : recover k p (own p q).2 (own p (output k q v)) = own p v := by
    cases p <;> exact inverse k _ _ _
  have arg : Compare.contract.inputs.localInput p (input k q) = order k (own p q).1 := by
    cases p <;> rfl
  have arg' : (contract k).inputs.localInput p q = own p q := rfl
  simp only [real, Draw.expect_bind, Draw.expect]
  rw [Compare.joint a p (input k q), ← output_law k q]
  simp only [arg, arg', plan, Draw.expect_bind, Draw.expect, undo]

end Second

def wire (_ : Bool) (v : Shares) (b : Word) : Input := (v,b)

def target (q : TwoInputs) :=
  combine k false (First.target k q)
    (Compare.target (order k q.1,order k q.2))

def contract := fresh (target k)
def real := Sequential.link wire (First.real a k) (Second.real a k)
def plan := Sequential.plan wire (First.mask k) (First.plan a k) (Second.plan a k)

theorem joint : (contract k).Matches (real a k) (plan a k) := by
  refine Sequential.joint _ wire (First.mask k) (First.joint a k) (Second.joint a k)
    rfl rfl rfl (First.local_law k) ?_
  intro q v hv
  change v.1 + v.2 = First.target k q at hv
  simp only [contract, Second.contract, fresh, Second.target, Sequential.wire, wire, hv]
  rfl

theorem certified : Certified (contract k).spec (real a k) := (contract k).certify (joint a k)
def operator := (contract k).operator (certified a k)
theorem secure : Realizes (operator a k).protocol (operator a k).ideal :=
  (operator a k).realization

theorem honest (κ : Nat) (p : Bool) (q : TwoInputs) :
    (∃ o, Returns (contract k).inputs (real a k) κ p q o) ∧
    (∀ o, Returns (contract k).inputs (real a k) κ p q o → join o = target k q) :=
  (contract k).honest (certified a k).correct κ p q

/-- Clear relation requested by the caller. -/
def test (x y : Word) : Bool :=
  match k with
  | .gt => decide (x.toInt > y.toInt)
  | .ge => decide (x.toInt ≥ y.toInt)
  | .le => decide (x.toInt ≤ y.toInt)
  | .eq => decide (x.toInt = y.toInt)
  | .ne => decide (x.toInt ≠ y.toInt)

/-- The order tests use one direction each. Equality and disequality
need only exclude the antipodal pair modulo 2^64. -/
def Safe (x y : Word) : Prop :=
  match k with
  | .gt | .le => ¬ y.ssubOverflow x
  | .ge => ¬ x.ssubOverflow y
  | .eq | .ne => x - y ≠ BitVec.intMin 64

/-- Ring expressions without any range assumptions. -/
def formula (x y : Word) : Word :=
  let f := Logic.indicator (Logic.lt x y)
  let b := Logic.indicator (Logic.lt y x)
  match k with
  | .gt => b
  | .ge => 1 - f
  | .le => 1 - b
  | .eq => 1 - b - f
  | .ne => b + f

theorem formula_correct (q : TwoInputs) :
    target k q = formula k (left q) (right q) := by
  cases k <;> simp [target, First.target, Compare.target, order, dual, complement,
    combine, formula, left, right, BitVec.sub_sub]

private theorem complemented (b : Bool) :
    1 - Logic.indicator b = Logic.indicator (!b) := by
  cases b <;> simp [Logic.indicator, B2A.bit]

private theorem opposite (x y : Word) : y - x = -(x - y) := by
  rw [BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem zero_diff (x y : Word) :
    (x-y).toInt = 0 ↔ x.toInt = y.toInt := by
  rw [show (0 : Int) = (0#64).toInt from rfl, BitVec.toInt_inj, BitVec.toInt_inj,
    BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

/-- The sum of the two sign bits is a disequality bit unless the
nonzero difference is its own additive inverse. The individual signs
can be wrong as signed-order tests and still add up correctly. -/
theorem sum_signs (x y : Word) (h : x-y ≠ BitVec.intMin 64) :
    formula .ne x y = Logic.indicator (decide (x.toInt ≠ y.toInt)) := by
  have d := zero_diff x y
  simp only [formula, Logic.lt, Logic.top_negative, opposite x y,
    BitVec.toInt_neg_of_ne_intMin h]
  rcases lt_trichotomy (x-y).toInt 0 with a | a | a
  · rw [decide_eq_true a, decide_eq_true ((not_congr d).mp a.ne),
      decide_eq_false (not_lt.mpr (neg_nonneg.mpr a.le))]
    rfl
  · simp [a, d.mp a, Logic.indicator, B2A.bit]
  · rw [decide_eq_true ((not_congr d).mp a.ne'), decide_eq_false (not_lt.mpr a.le),
      decide_eq_true (neg_neg_of_pos a)]
    rfl

theorem pair_failure (x y : Word) (h : x-y = BitVec.intMin 64) :
    formula .eq x y = -1 ∧ formula .ne x y = 2 := by
  simp only [formula, Logic.lt, opposite x y, h, BitVec.neg_intMin]
  decide +kernel

theorem formula_signed (x y : Word) (h : Safe k x y) :
    formula k x y = Logic.indicator (test k x y) := by
  cases k with
  | gt => exact congrArg Logic.indicator (Logic.lt_signed y x h)
  | ge =>
    change 1 - Logic.indicator (Logic.lt x y) = Logic.indicator (decide (x.toInt ≥ y.toInt))
    rw [complemented, Logic.lt_signed _ _ h]
    congr 1
    grind
  | le =>
    change 1 - Logic.indicator (Logic.lt y x) = Logic.indicator (decide (x.toInt ≤ y.toInt))
    rw [complemented, Logic.lt_signed _ _ h]
    congr 1
    grind
  | eq =>
    have inv : formula .eq x y = 1 - formula .ne x y := BitVec.sub_sub _ _ _
    rw [inv, sum_signs x y h, complemented]
    simp [test]
  | ne => exact sum_signs x y h

/-- The conventional condition on both subtractions implies all five
guards. Equality can also succeed when both overflow. -/
theorem safe_of_no_overflow (x y : Word)
    (h : ¬ x.ssubOverflow y) (g : ¬ y.ssubOverflow x) : Safe k x y := by
  have nonMin : x - y ≠ BitVec.intMin 64 := by
    intro e
    have r := BitVec.toInt_sub_of_not_ssubOverflow h
    have l := BitVec.toInt_sub_of_not_ssubOverflow g
    rw [e, BitVec.toInt_intMin] at r
    rw [opposite x y, e, BitVec.neg_intMin, BitVec.toInt_intMin] at l
    omega
  cases k <;> first | exact nonMin | exact h | exact g

private theorem lt_iff (x y : Word) :
    Logic.lt x y = decide (x.toInt < y.toInt) ↔ ¬ x.ssubOverflow y := by
  refine ⟨?_,Logic.lt_signed x y⟩
  intro h
  unfold Logic.lt at h
  rw [BitVec.ssubOverflow_eq, ← Logic.top_eq, ← Logic.top_eq, ← Logic.top_eq,
    h, Logic.top_negative, Logic.top_negative]
  grind

private theorem indicator_inj (b c : Bool) :
    Logic.indicator b = Logic.indicator c ↔ b = c := by cases b <;> cases c <;> decide +kernel

/-- Sharp condition for the reconstructed ring expression to be the
desired indicator, independent of all masks and transcripts. -/
theorem formula_iff (x y : Word) :
    formula k x y = Logic.indicator (test k x y) ↔ Safe k x y := by
  refine ⟨?_, formula_signed k x y⟩
  intro h
  cases k with
  | gt => exact (lt_iff y x).mp ((indicator_inj _ _).mp h)
  | ge =>
    change 1 - Logic.indicator (Logic.lt x y) = Logic.indicator (decide (x.toInt ≥ y.toInt)) at h
    rw [complemented, indicator_inj] at h
    apply (lt_iff x y).mp
    grind
  | le =>
    change 1 - Logic.indicator (Logic.lt y x) = Logic.indicator (decide (x.toInt ≤ y.toInt)) at h
    rw [complemented, indicator_inj] at h
    apply (lt_iff y x).mp
    grind
  | eq =>
    intro e
    rw [(pair_failure x y e).1] at h
    have impossible (b : Bool) : (-1 : Word) ≠ Logic.indicator b := by cases b <;> decide +kernel
    exact impossible _ h
  | ne =>
    intro e
    rw [(pair_failure x y e).2] at h
    have impossible (b : Bool) : (2 : Word) ≠ Logic.indicator b := by cases b <;> decide +kernel
    exact impossible _ h

theorem signed_iff {κ : Nat} {p : Bool} {q : TwoInputs} {o : Shares}
    (h : Returns (contract k).inputs (real a k) κ p q o) :
    join o = Logic.indicator (test k (left q) (right q)) ↔ Safe k (left q) (right q) := by
  rw [(honest a k κ p q).2 o h, formula_correct, formula_iff]

theorem signed {κ : Nat} {p : Bool} {q : TwoInputs} {o : Shares}
    (safe : Safe k (left q) (right q))
    (h : Returns (contract k).inputs (real a k) κ p q o) :
    join o = Logic.indicator (test k (left q) (right q)) :=
  (signed_iff a k h).mpr safe

/-- Two unequal words yield ring values -1 and 2, not Boolean encodings. -/
theorem antipodal_example :
    let q : TwoInputs := ((BitVec.intMin 64,0),(0,0))
    left q ≠ right q ∧ target .eq q = -1 ∧ target .ne q = 2 := by decide +kernel

/-- Both differences overflow here. Their two signs still add up to 1. -/
theorem overflow_example :
    let x := BitVec.intMax 64
    let y : Word := -2
    x.ssubOverflow y ∧ y.ssubOverflow x ∧
    formula .eq x y = 0 ∧ formula .ne x y = 1 := by decide +kernel

end CrypTen.Relations
