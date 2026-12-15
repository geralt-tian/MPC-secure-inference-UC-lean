import MpcUC.SeafIntervalPorts
import MpcUC.SeafSelectors

/-!
Online activation selection with shared inputs. The nonlinear oracle is a
public, total function on encoded words. Its approximation guarantee is a
separate obligation. Each ideal SS, non-linear evaluation and interval call
returns freshly masked shares. The local view records all intermediate replies.
Their operands are functions of these replies, the local input and public
parameters. Only the final output share is released at delivery.
-/
set_option autoImplicit false
namespace Study.SEAF.Selectors
open PortUC Intervals

variable {n : Nat} {A B : Type}

abbrev W (n : Nat) := BitVec n
abbrev Words (n : Nat) := Pair (W n)

def reshare (x : W n) : Draw (Words n) :=
  (uniform n).bind fun r => .pure (r,x-r)

def join (a : Words n) : W n := a.1+a.2

private theorem join_mask (x r : W n) : join (r,x-r) = x :=
  (BitVec.add_comm r (x-r)).trans (BitVec.sub_add_cancel _ _)

/-- Eliminating one ideal word reply leaves just one fresh local word. -/
private theorem word_step (p : Bool) (x : W n) {f : Words n → Rat} {g : W n → Rat}
    (he : ∀ a, join a = x → f a = g (atParty p a)) :
    (reshare x).expect f = (uniform n).expect g := by
  simp only [reshare, Draw.expect_bind, Draw.expect]
  have h (r : W n) := he (r,x-r) (join_mask _ _)
  simp only [h]
  cases p
  · rfl
  · exact uniform_sub x g

private theorem on_support (d : Draw A) {P : A → Prop} (ok : d.All P)
    {f g : A → Rat} (he : ∀ a, P a → f a = g a) : d.expect f = d.expect g := by
  induction d with
  | pure a => exact he a ok
  | coin l r hl hr =>
    simp only [Draw.All] at ok
    simp only [Draw.expect, hl ok.1, hr ok.2]

def random2 : Draw Bits :=
  .coin (.coin (.pure (false,false)) (.pure (false,true)))
        (.coin (.pure (true,false)) (.pure (true,true)))

def random3 : Draw Triple :=
  random2.bind fun b => .coin (.pure (b.1,b.2,false)) (.pure (b.1,b.2,true))

private theorem bits_step (p : Bool) (v : Bits) {f : Pair Bits → Rat} {g : Bits → Rat}
    (he : ∀ a, joinBits a = v → f a = g (atParty p a)) :
    (splitBits v).expect f = random2.expect g := by
  rw [on_support _ (splitBits_ok v) (g := fun a => g (atParty p a)) he]
  obtain ⟨a,b⟩ := v
  cases p <;> cases a <;> cases b <;> simp [splitBits, random2, Draw.expect, atParty] <;> grind

private theorem triple_step (p : Bool) (v : Triple)
    {f : Pair Triple → Rat} {g : Triple → Rat}
    (he : ∀ a, joinTriple a = v → f a = g (atParty p a)) :
    (splitTriple v).expect f = random3.expect g := by
  rw [on_support _ (splitTriple_ok v) (g := fun a => g (atParty p a)) he]
  obtain ⟨a,b,c⟩ := v
  cases p <;> cases a <;> cases b <;> cases c <;>
    simp [splitTriple, splitBits, splitBit, share, appendBit, random3, random2,
      Draw.bind, Draw.expect, atParty] <;> grind

def selectorIdeal (target : Pair A → W n) (p : Bool) :
    Port (Pair A) (Words n) (A × W n) Unit := fun q =>
  (reshare (target q)).bind fun o => .pure (o,(atParty p q, atParty p o),())

def selectorSpec (target : Pair A → W n) : Spec (Pair A) (Words n) A (W n) where
  ideal p := delay (selectorIdeal target p) id
  post q o := join o = target q
  sound := by
    intro p q
    simp only [delay, selectorIdeal, reshare, Draw.all_bind, Draw.All]
    have h (d : Draw (W n)) : d.All (fun r => join (r, target q-r) = target q) := by
      induction d with
      | pure => exact join_mask _ _
      | coin _ _ hl hr => exact ⟨hl,hr⟩
    exact h _
  stable := by
    intro p p' q f
    simp only [delay, selectorIdeal, Draw.expect_bind, Draw.expect]

def selectorSim (early : A → Draw B) (l : A × W n) : Draw (B × W n) :=
  (early l.1).bind fun v => .pure (v,l.2)

private theorem certify {target : Pair A → W n} {early : A → Draw B}
    {P : Bool → Port (Pair A) (Words n) B (W n)}
    (law : ∀ p, LocalLaw (P p) (selectorIdeal target p) (selectorSim early)) :
    Certified (selectorSpec target) P := by
  have causal : SplitLaw (selectorSim (n:=n) early) id
      (fun x => (early x).bind fun v => .pure (v,id)) := by
    intro l f
    simp only [selectorSim, id, Draw.expect_bind, Draw.expect]
  exact ⟨fun p => (law p).delay causal⟩

/-- A freshly reshared SS reply for the selected value. -/
def ss (b : Bool) (yes no : W n) := reshare (if b then yes else no)

/-! ### Algorithm 6, using the two SS calls from the ELU implementation -/

structure Local6 (n : Nat) where
  x : W n
  left : W n
  right : W n

structure View6 (n : Nat) where
  input : Local6 n
  flags : Bits
  z : W n
  first : W n

/-- The reference is the three-branch function, independent of the selector. -/
def target6 (h : Nat) (core : W n → W n) (q : Pair (Local6 n)) : W n :=
  let x := q.1.x + q.2.x
  if x.toInt < -2^h then q.1.left + q.2.left
  else if x.toInt < 0 then core x else q.1.right + q.2.right

def port6 (h : Nat) (core : W n → W n) (p : Bool) :
    Port (Pair (Local6 n)) (Words n) (View6 n) (W n) := fun q =>
  let x := q.1.x + q.2.x
  (splitBits (cate2 h x.toInt)).bind fun flags =>
  (reshare (core x)).bind fun z =>
  let b := joinBits flags
  (ss b.1 (q.1.right + q.2.right) (join z)).bind fun first =>
  (ss (b.1 ^^ b.2) (join first) (q.1.left + q.2.left)).bind fun o =>
  .pure (o,⟨atParty p q, atParty p flags, atParty p z, atParty p first⟩,atParty p o)

def early6 (q : Local6 n) : Draw (View6 n) :=
  random2.bind fun flags => (uniform n).bind fun z => (uniform n).bind fun first =>
    .pure ⟨q,flags,z,first⟩

private theorem nested6 (h : Nat) (x : Int) (l z r : W n) :
    let b := cate2 h x
    (if b.1 ^^ b.2 then (if b.1 then r else z) else l) =
      if x < -2^h then l else if x < 0 then z else r := by
  have hd : 0 < (2:Int)^h := Int.pow_pos (by decide)
  simp only [cate2, decide_eq_true_eq]
  grind

theorem alg6_law (h : Nat) (core : W n → W n) (p : Bool) :
    LocalLaw (port6 h core p) (selectorIdeal (target6 h core) p) (selectorSim early6) := by
  intro q f
  simp only [port6, ss, selectorIdeal, selectorSim, Draw.expect_bind, Draw.expect]
  rw [Draw.exchange (reshare (target6 h core q)) (early6 (atParty p q))
    (fun o v => f (o,v,atParty p o))]
  simp only [early6, Draw.expect_bind, Draw.expect]
  apply bits_step
  intro flags hf
  apply word_step
  intro z hz
  rw [hf,hz]
  apply word_step
  intro m hm
  rw [hm, nested6]
  rfl

theorem alg6_accepted (h : Nat) (core : W n → W n) :
    Certified (selectorSpec (target6 h core)) (port6 h core) :=
  certify (alg6_law h core)

/-- Relate the finite-word reference to the corrected integer formula. -/
theorem alg6_word (h : Nat) (core : W n → W n) (q : Pair (Local6 n)) :
    let x := q.1.x + q.2.x
    let b := cate2 h x.toInt
    target6 h core q = BitVec.ofInt n (select6 (q.1.left + q.2.left).toInt
      (core x).toInt (q.1.right + q.2.right).toInt b.1 b.2) := by
  simp only [target6, alg6_correct]
  split
  · rw [BitVec.ofInt_toInt]
  · split <;> rw [BitVec.ofInt_toInt]

/-! ### Algorithm 7, nonnegative-side oracle followed by parity restoration -/

structure Local7 (n : Nat) where
  x : W n
  outer : W n

structure View7 (n : Nat) where
  input : Local7 n
  flags : Triple
  folded : W n
  z : W n
  mag : W n

/-- Only the first party applies the public correction to the negative branch. -/
theorem alg7_neg_local (a b d : W n) : (-a-d) + -b = -(a+b)-d := by
  rw [BitVec.neg_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [BitVec.add_comm (-d)]

private def adjust (δ : Bool) (x : W n) : W n :=
  -x - BitVec.ofInt n (if δ then 1 else 0)

private theorem adjusted (δ : Bool) (x : W n) :
    (if 0 ≤ x.toInt then x else adjust δ x) = BitVec.ofInt n (foldInput δ x.toInt) := by
  simp only [foldInput]
  split
  · rw [BitVec.ofInt_toInt]
  · unfold adjust
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg,
      BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]

def target7 (h : Nat) (odd δ : Bool) (core : W n → W n) (q : Pair (Local7 n)) : W n :=
  let x := (q.1.x + q.2.x).toInt
  let mag := if -2^h ≤ x ∧ x < 2^h then core (BitVec.ofInt n (foldInput δ x))
    else q.1.outer + q.2.outer
  if x < 0 ∧ odd then -mag else mag

def port7 (h : Nat) (odd δ : Bool) (core : W n → W n) (p : Bool) :
    Port (Pair (Local7 n)) (Words n) (View7 n) (W n) := fun q =>
  let x := q.1.x + q.2.x
  (splitTriple (cate3 h x.toInt)).bind fun flags =>
  let b := joinTriple flags
  (ss b.1 x (adjust δ x)).bind fun folded =>
  (reshare (core (join folded))).bind fun z =>
  (ss (b.2.1 ^^ b.2.2) (join z) (q.1.outer + q.2.outer)).bind fun mag =>
  (ss b.1 (join mag) (if odd then -(join mag) else join mag)).bind fun o =>
  .pure (o, ⟨atParty p q, atParty p flags, atParty p folded, atParty p z, atParty p mag⟩,
    atParty p o)

def early7 (q : Local7 n) : Draw (View7 n) :=
  random3.bind fun flags => (uniform n).bind fun folded =>
    (uniform n).bind fun z => (uniform n).bind fun mag =>
      .pure ⟨q,flags,folded,z,mag⟩

private theorem nested7 (h : Nat) (odd : Bool) (x : Int) (z outer : W n) :
    let b := cate3 h x
    let m := if b.2.1 ^^ b.2.2 then z else outer
    (if b.1 then m else if odd then -m else m) =
      let y := if -2^h ≤ x ∧ x < 2^h then z else outer
      if x < 0 ∧ odd then -y else y := by
  have hd : 0 < (2:Int)^h := Int.pow_pos (by decide)
  simp only [cate3, cate2, decide_eq_true_eq]
  grind

theorem alg7_law (h : Nat) (odd δ : Bool) (core : W n → W n) (p : Bool) :
    LocalLaw (port7 h odd δ core p) (selectorIdeal (target7 h odd δ core) p)
      (selectorSim early7) := by
  intro q f
  simp only [port7, ss, selectorIdeal, selectorSim, Draw.expect_bind, Draw.expect]
  rw [Draw.exchange (reshare (target7 h odd δ core q)) (early7 (atParty p q))
    (fun o v => f (o,v,atParty p o))]
  simp only [early7, Draw.expect_bind, Draw.expect]
  apply triple_step
  intro flags hf
  apply word_step
  intro folded ha
  rw [hf] at ha
  simp only [cate3, cate2, decide_eq_true_eq, adjusted] at ha
  apply word_step
  intro z hz
  rw [ha] at hz
  apply word_step
  intro m hm
  rw [hz,hf] at hm
  rw [hm,hf,nested7]
  rfl

theorem alg7_accepted (h : Nat) (odd δ : Bool) (core : W n → W n) :
    Certified (selectorSpec (target7 h odd δ core)) (port7 h odd δ core) :=
  certify (alg7_law h odd δ core)

/-- Exact encoded agreement includes modular negation of the output word. -/
theorem alg7_word (h : Nat) (odd δ : Bool) (core : W n → W n) (q : Pair (Local7 n)) :
    target7 h odd δ core q = BitVec.ofInt n
      (evaluate7 odd δ h (fun x => (core (BitVec.ofInt n x)).toInt)
        (q.1.x + q.2.x).toInt (q.1.outer + q.2.outer).toInt) := by
  rw [alg7_correct]
  simp only [target7, signedOutput]
  split <;> split <;> simp only [BitVec.ofInt_neg, BitVec.ofInt_toInt]

end Study.SEAF.Selectors
