import MpcUC.SeafIntervals
import MpcUC.SeafChain
import MpcUC.Operator
import MpcUC.Uniform

/-!
Two-stage ports for SEAF Algorithms 1, 3 and 4. TR gives fresh additive
shares of the exact reduced word. The second stage runs Zero, Algorithm 2,
or Algorithm 2 together with Zero. Its output bits use independent XOR masks.
The specification discloses the local input at activation and local output
only at delivery. Widths and the optional public shift are service parameters.
-/
set_option autoImplicit false

namespace Study.SEAF.Intervals
open PortUC
variable {k h : Nat} {B L : Type}

abbrev Pair (A : Type) := A × A
abbrev Shares (k h : Nat) := Pair (Input k h)
abbrev SmallPair (k : Nat) := Pair (Reduced k)

structure TRView (k h : Nat) where
  input : Input k h
  shifted : Input k h
  reply : Reduced k

def trView (p : Bool) (pre : Input k h → Input k h) (x : Input k h) (m : Reduced k) :
    TRView k h := ⟨x, if p then x else pre x, m⟩

def trPort (k h : Nat) (pre : Input k h → Input k h) (p : Bool) :
    Port (Shares k h) (SmallPair k) (TRView k h) Unit := fun q =>
  (uniform (k+1)).bind fun r =>
    let s := (r, tr k h (pre q.1 + q.2) - r)
    .pure (s, trView p pre (atParty p q) (atParty p s), ())

def testPort (p : Bool) (pred : SmallPair k → Draw (Pair B))
    (emit : Reduced k → B → L) : Port (SmallPair k) (Pair B) L Unit := fun s =>
  (pred s).bind fun o => .pure (o, emit (atParty p s) (atParty p o), ())

def testHybrid (k h : Nat) (pre : Input k h → Input k h) (pred : SmallPair k → Draw (Pair B))
    (emit : Reduced k → B → L) (p : Bool) :=
  hybrid (trPort k h pre p) (fun _ s => s) (testPort p pred emit)

def trSim (pre : Input k h → Input k h) (emit : Reduced k → B → L) (p : Bool)
    (l : Input k h × B) : Draw (TRView k h × L) :=
  (uniform (k+1)).bind fun r => .pure (trView p pre l.1 r, emit r l.2)

def testIdeal (k h : Nat) (sample : Input k h → Draw (Pair B)) (p : Bool) :
    Port (Shares k h) (Pair B) (Input k h × B) Unit := fun q =>
  (sample (q.1+q.2)).bind fun o => .pure (o, (atParty p q, atParty p o), ())

/-- A single simulator covers all three interval tests. It redraws the
corrupted party's local TR reply, even when that party is the second one. -/
theorem test_law (pre : Input k h → Input k h) (pred : SmallPair k → Draw (Pair B))
    (emit : Reduced k → B → L) (sample : Input k h → Draw (Pair B))
    (ok : ∀ a b : Input k h, ∀ s : SmallPair k, s.1+s.2 = tr k h (pre a+b) →
      pred s = sample (a+b)) (p : Bool) :
    LocalLaw (testHybrid k h pre pred emit p) (testIdeal k h sample p) (trSim pre emit p) := by
  rintro ⟨a,b⟩ f
  let t := tr k h (pre a+b)
  let score := fun (o : Pair B) (r : Reduced k) =>
    f (o, trView p pre (atParty p (a,b)) r, emit r (atParty p o))
  have he (r : Reduced k) : pred (r, tr k h (pre a+b) - r) = sample (a+b) :=
    ok a b _ ((BitVec.add_comm r (t-r)).trans (BitVec.sub_add_cancel _ _))
  simp only [testHybrid, hybrid, trPort, testPort, testIdeal, trSim, Draw.expect_bind,
    Draw.expect, he]
  rw [Draw.exchange (sample (a+b)) (uniform (k+1)) score]
  let g := fun r => (sample (a+b)).expect fun o => score o r
  change (uniform (k+1)).expect (fun r => g (atParty p (r,t-r))) = (uniform (k+1)).expect g
  cases p
  · rfl
  · exact uniform_sub t g

/-- A late output is sufficient. The first observation and the function
receiving the second one are fixed before any output bit arrives. -/
theorem tr_split (pre : Input k h → Input k h) (emit : Reduced k → B → L) (p : Bool) :
    SplitLaw (trSim pre emit p) id (fun x => (uniform (k+1)).bind fun r =>
      .pure (trView p pre x r, emit r)) := by
  intro l f
  simp only [trSim, Draw.expect_bind, Draw.expect, id]

def testSpec (k h : Nat) (sample : Input k h → Draw (Pair B))
    (post : Input k h → Pair B → Prop) (ok : ∀ x, (sample x).All (post x)) :
    Spec (Shares k h) (Pair B) (Input k h) B where
  ideal p := delay (testIdeal k h sample p) id
  post q := post (q.1+q.2)
  sound := by
    intro p q
    simp only [delay, testIdeal, Draw.all_bind, Draw.All]
    exact ok _
  stable := by
    intro p p' q f
    simp only [delay, testIdeal, Draw.expect_bind, Draw.expect]

private theorem accept {T : Type} {P : Bool → Port (Shares k h) (Pair B) (TRView k h) T}
    {sample : Input k h → Draw (Pair B)} {pre : Input k h → Input k h}
    {emit : Reduced k → B → T} {post : Input k h → Pair B → Prop}
    {ok : ∀ x, (sample x).All (post x)}
    (law : ∀ p, LocalLaw (P p) (testIdeal k h sample p) (trSim pre emit p)) :
    Certified (testSpec k h sample post ok) P :=
  ⟨fun p => (law p).delay (tr_split pre emit p)⟩

/-! ### Algorithm 1 -/

def splitBit (b : Bool) : Draw Bits := .coin (.pure (share b false)) (.pure (share b true))

private theorem splitBit_ok (b : Bool) : (splitBit b).All (fun s => (s.1 ^^ s.2) = b) := by
  cases b <;> exact ⟨rfl, rfl⟩

def single (w : Window k h) (x : Input k h) : Bool :=
  decide (w.left ≤ x.toInt ∧ x.toInt < w.left + 2^h)

def zeroSample (s : SmallPair k) : Draw Bits := splitBit (decide (s.1+s.2 = 0))

def singlePort (w : Window k h) := testHybrid k h (shift w) zeroSample Prod.mk
def singleSpec (w : Window k h) :=
  testSpec k h (fun x => splitBit (single w x))
    (fun x s => (s.1 ^^ s.2) = single w x) (fun _ => splitBit_ok _)

theorem alg1_law (w : Window k h) (p : Bool) :
    LocalLaw (singlePort w p) (testIdeal k h (fun x => splitBit (single w x)) p)
      (trSim (shift w) Prod.mk p) := by
  apply test_law
  intro a b s hs
  rw [shift_local] at hs
  simp only [zeroSample, hs]
  exact congrArg splitBit (alg1_correct w (a+b))

theorem alg1_accepted (w : Window k h) : Certified (singleSpec w) (singlePort w) :=
  accept (alg1_law w)

/-! ### Algorithm 3 -/

def splitBits (v : Bits) : Draw Outputs :=
  let out := fun a b => Draw.pure ((a,b), (v.1 ^^ a, v.2 ^^ b))
  .coin (.coin (out false false) (out false true)) (.coin (out true false) (out true true))

def joinBits (o : Outputs) : Bits := (o.1.1 ^^ o.2.1, o.1.2 ^^ o.2.2)

theorem splitBits_ok (v : Bits) : (splitBits v).All (fun o => joinBits o = v) := by
  obtain ⟨x,y⟩ := v
  cases x <;> cases y <;> exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

def pairSample (s : SmallPair k) : Draw Outputs :=
  let q := request s
  splitBits (expected q.H q.a q.b)

def pairEmit (r : Reduced k) (o : Bits) : Study.SEAF.Leak := ⟨2^k, parse r, o⟩

def pairPort (k h : Nat) := testHybrid k h id pairSample pairEmit
def pairSpec (k h : Nat) :=
  testSpec k h (fun x => splitBits (cate2 h x.toInt))
    (fun x o => joinBits o = cate2 h x.toInt) (fun _ => splitBits_ok _)

theorem alg3_law (k h : Nat) (p : Bool) :
    LocalLaw (pairPort k h p) (testIdeal k h (fun x => splitBits (cate2 h x.toInt)) p)
      (trSim id pairEmit p) :=
  test_law _ _ _ _ (fun a b s hs => congrArg splitBits (alg3_expected (a+b) s hs)) p

theorem alg3_accepted (k h : Nat) : Certified (pairSpec k h) (pairPort k h) :=
  accept (alg3_law k h)

/-! ### Algorithm 4 -/

def appendBit (o : Outputs) (s : Bits) : Pair Triple :=
  ((o.1.1, o.1.2, s.1), (o.2.1, o.2.2, s.2))

def joinTriple (o : Pair Triple) : Triple :=
  (o.1.1 ^^ o.2.1, o.1.2.1 ^^ o.2.2.1, o.1.2.2 ^^ o.2.2.2)

def splitTriple (v : Triple) : Draw (Pair Triple) :=
  (splitBits (v.1,v.2.1)).bind fun o =>
    (splitBit v.2.2).bind fun s => .pure (appendBit o s)

theorem splitTriple_ok (v : Triple) :
    (splitTriple v).All (fun o => joinTriple o = v) := by
  obtain ⟨x,y,z⟩ := v
  cases x <;> cases y <;> cases z <;>
    exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩

def tripleSample (s : SmallPair k) : Draw (Pair Triple) :=
  (pairSample s).bind fun o => (zeroSample s).bind fun v => .pure (appendBit o v)

def triplePort (k h : Nat) := testHybrid k h id tripleSample Prod.mk
def tripleSpec (k h : Nat) :=
  testSpec k h (fun x => splitTriple (cate3 h x.toInt))
    (fun x o => joinTriple o = cate3 h x.toInt) (fun _ => splitTriple_ok _)

theorem alg4_law (k h : Nat) (p : Bool) :
    LocalLaw (triplePort k h p) (testIdeal k h (fun x => splitTriple (cate3 h x.toInt)) p)
      (trSim id Prod.mk p) := by
  apply test_law
  intro a b s hs
  change s.1+s.2 = tr k h (a+b) at hs
  simp only [tripleSample, pairSample, alg3_expected (a+b) s hs, zeroSample, hs, tr_zero]
  rfl

theorem alg4_accepted (k h : Nat) : Certified (tripleSpec k h) (triplePort k h) :=
  accept (alg4_law k h)

end Study.SEAF.Intervals
