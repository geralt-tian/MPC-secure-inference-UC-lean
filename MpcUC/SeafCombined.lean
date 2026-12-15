import MpcUC.SeafAffine
import MpcUC.SeafIntervalChains
import MpcUC.SeafSelectorPorts
import MpcUC.SeafEndToEnd

/-!
SEAF Algorithms 3/4, 5 and 6/7 in a single activation. The observed party
sees its own complete traces of the expanded category and affine calls before
the selector output is delivered. Internal calls cannot be scheduled separately.
The rounding bit is fixed publicly, independently of Algorithm 7's fold option.
-/

set_option autoImplicit false
namespace Study.SEAF.Combined
open PortUC Precision Intervals Selectors

variable {g : Grid} {c : Config} (a : Affine.Params g c) (b : Bool)

/-- Override any original noise kernel with one fixed rounding bit. -/
def fixed : Affine.Params g c := { a with noise := fun _ => .pure b }

def encoded (x : Int) : Int :=
  affine g c (a.table (index g x)) x (Affine.delta b)

def core (x : W g.bits) : W g.bits := BitVec.ofInt g.bits (encoded a b x.toInt)

theorem eval5 (q : Words g.bits) : Affine.result (fixed a b) q b = core a b (join q) :=
  Affine.algorithm5 (fixed a b) q b

abbrev Trace5 (g : Grid) (c : Config) :=
  (W g.bits × Affine.Tape g c) × Words g.bits

def replay5 (x z : W g.bits) := Shared.simulate (Affine.program (fixed a b)) (x,z)

/-- For every additive decomposition, the output law is a fresh sharing
of the same encoded value. Reconstructing the view needs the local input. -/
theorem joint5 (p : Bool) (q : Words g.bits) (f : Words g.bits × Trace5 g c → Rat) :
    (Affine.service (fixed a b) p q).expect f =
      (reshare (core a b (join q))).expect fun z =>
        (replay5 a b (atParty p q) (atParty p z)).expect fun t => f (z,t) := by
  refine Eq.trans (Shared.joint (Affine.program (fixed a b)) p q f) ?_
  have he : Shared.sample (Affine.program (fixed a b)) q = reshare (core a b (join q)) := by
    rw [← eval5]
    rfl
  rw [Shared.ideal, he, Draw.expect_bind]
  rfl

theorem shares5 (p : Bool) (q q' : Words g.bits) (h : join q = join q')
    (f : Words g.bits → Rat) :
    (Affine.service (fixed a b) p q).expect (fun z => f z.1) =
      (Affine.service (fixed a b) p q').expect (fun z => f z.1) := by
  simp only [joint5, Draw.expect_const, h]

private def k (g : Grid) := g.bits - g.h - 1

private def castWord (g : Grid) (x : W g.bits) : Input (k g) g.h :=
  x.setWidth (k g + g.h + 1)

private def castPair (g : Grid) (q : Words g.bits) : Shares (k g) g.h :=
  (castWord g q.1, castWord g q.2)

private theorem cast_sum (g : Grid) (q : Words g.bits) :
    ((castPair g q).1 + (castPair g q).2).toInt = (join q).toInt := by
  have hw : k g + g.h + 1 = g.bits := by have := g.hw; unfold k; omega
  have he (n : Nat) (hn : n = g.bits) :
      (q.1.setWidth n + q.2.setWidth n).toInt = (join q).toInt := by
    rw [hn, BitVec.setWidth_eq, BitVec.setWidth_eq]
    rfl
  exact he _ hw

abbrev Trace3 (g : Grid) := (TRView (k g) g.h × Unit) × Early × Late
abbrev Trace4 (g : Grid) :=
  (TRView (k g) g.h × Unit) × (Early × Late) × (Reduced (k g) × Bool)

def replay3 (g : Grid) (p : Bool) (x : W g.bits) (r : Bits) : Draw (Trace3 g) :=
  chainSim (trSim id pairEmit p) (fun v => .pure (v,())) (simulate p) (castWord g x,r)

def replay4 (g : Grid) (p : Bool) (x : W g.bits) (r : Triple) : Draw (Trace4 g) :=
  chainSim (trSim id Prod.mk p) (fun v => .pure (v,())) (dreluZeroSim (k g) p) (castWord g x,r)

private theorem joint3 (g : Grid) (p : Bool) (q : Words g.bits)
    (f : Outputs × Trace3 g → Rat) :
    (alg3_expanded (k g) g.h p (castPair g q)).expect f =
      (splitBits (cate2 g.h (join q).toInt)).expect fun r =>
        (replay3 g p (atParty p q) (atParty p r)).expect fun t => f (r,t) := by
  have h := alg3_law (k g) g.h p
  unfold pairPort testHybrid at h
  refine Eq.trans (h.chain (LocalLaw.identity _) (drelu_law (k g) p) (castPair g q) f) ?_
  simp only [testIdeal, Draw.expect_bind, Draw.expect, cast_sum]
  cases p <;> rfl

private theorem joint4 (g : Grid) (p : Bool) (q : Words g.bits)
    (f : Pair Triple × Trace4 g → Rat) :
    (alg4_expanded (k g) g.h p (castPair g q)).expect f =
      (splitTriple (cate3 g.h (join q).toInt)).expect fun r =>
        (replay4 g p (atParty p q) (atParty p r)).expect fun t => f (r,t) := by
  have h := alg4_law (k g) g.h p
  unfold triplePort testHybrid at h
  refine Eq.trans (h.chain (LocalLaw.identity _) (dreluZero_law (k g) p) (castPair g q) f) ?_
  simp only [testIdeal, Draw.expect_bind, Draw.expect, cast_sum]
  cases p <;> rfl

variable {A B V O E T : Type} {n : Nat}

/-- A subcall stores its transcript alongside the continuation's early view. -/
private def link (d : Draw (A × V)) (next : A → Draw (O × E × T)) :
    Draw (O × (E × V) × T) :=
  d.bind fun t => (next t.1).bind fun z => .pure (z.1,(z.2.1,t.2),z.2.2)

private theorem link_eq {d : Draw (A × V)} {sample : Draw A} {sim : A → Draw V}
    (h : ∀ f, d.expect f = sample.expect fun x => (sim x).expect fun t => f (x,t))
    (next : A → Draw (O × E × T)) (f : O × (E × V) × T → Rat) :
    (link d next).expect f = sample.expect fun x => (next x).expect fun z =>
      (sim x).expect fun t => f (z.1,(z.2.1,t),z.2.2) := by
  simp only [link, Draw.expect_bind, Draw.expect]
  rw [h]
  apply Draw.congr
  exact fun x => Draw.exchange (sim x) (next x) (fun t z => f (z.1,(z.2.1,t),z.2.2))

private theorem enrich {target : Pair A → W n} {early : A → Draw B}
    {P : Bool → Port (Pair A) (Words n) B (W n)}
    {R : Bool → Port (Pair A) (Words n) E (W n)}
    (law : ∀ p, LocalLaw (P p) (selectorIdeal target p) (selectorSim early))
    (extend : Bool → B → Draw E)
    (eq : ∀ p q f, (R p q).expect f = (P p q).expect fun z =>
      (extend p z.2.1).expect fun v => f (z.1,v,z.2.2)) :
    Certified (selectorSpec target) R := by
  constructor
  intro p
  let initial := fun x => (early x).bind (extend p)
  have joint : LocalLaw (R p) (selectorIdeal target p) (selectorSim initial) := by
    intro q f
    rw [eq, law p q]
    simp only [initial, selectorSim, Draw.expect_bind, Draw.expect]
  apply joint.delay (plan := fun x => (initial x).bind fun v => .pure (v,id))
  intro l f
  simp only [selectorSim, id, Draw.expect_bind, Draw.expect]

def service6 (p : Bool) :
    Port (Pair (Local6 g.bits)) (Words g.bits)
      ((View6 g.bits × Trace5 g c) × Trace3 g) (W g.bits) := fun q =>
  let x := (q.1.x,q.2.x)
  link (alg3_expanded (k g) g.h p (castPair g x)) fun flags =>
  link (Affine.service (fixed a b) p x) fun z =>
  let s := joinBits flags
  (ss s.1 (q.1.right + q.2.right) (join z)).bind fun first =>
  (ss (s.1 ^^ s.2) (join first) (q.1.left + q.2.left)).bind fun o =>
  .pure (o,⟨atParty p q, atParty p flags, atParty p z, atParty p first⟩,atParty p o)

theorem accepted6 : Certified (selectorSpec (target6 g.h (core a b))) (service6 a b) := by
  apply enrich (alg6_law g.h (core a b)) (fun p v =>
    (replay5 a b v.input.x v.z).bind fun t =>
      (replay3 g p v.input.x v.flags).bind fun s => .pure ((v,t),s))
  intro p q f
  simp only [service6, link_eq (joint3 g p _), link_eq (joint5 a b p _),
    port6, Draw.expect_bind, Draw.expect]
  cases p <;> rfl

def service7 (odd fold : Bool) (p : Bool) :
    Port (Pair (Local7 g.bits)) (Words g.bits)
      ((View7 g.bits × Trace5 g c) × Trace4 g) (W g.bits) := fun q =>
  let x := (q.1.x,q.2.x)
  link (alg4_expanded (k g) g.h p (castPair g x)) fun flags =>
  let s := joinTriple flags
  (ss s.1 (join x) (-(join x) - BitVec.ofInt _ (if fold then 1 else 0))).bind fun folded =>
  link (Affine.service (fixed a b) p folded) fun z =>
  (ss (s.2.1 ^^ s.2.2) (join z) (q.1.outer + q.2.outer)).bind fun mag =>
  (ss s.1 (join mag) (if odd then -(join mag) else join mag)).bind fun o =>
  .pure (o,⟨atParty p q, atParty p flags, atParty p folded, atParty p z, atParty p mag⟩,
    atParty p o)

theorem accepted7 (odd fold : Bool) :
    Certified (selectorSpec (target7 g.h odd fold (core a b))) (service7 a b odd fold) := by
  apply enrich (alg7_law g.h odd fold (core a b)) (fun p v =>
    (replay5 a b v.folded v.z).bind fun t =>
      (replay4 g p v.input.x v.flags).bind fun s => .pure ((v,t),s))
  intro p q f
  simp only [service7, link_eq (joint4 g p _), link_eq (joint5 a b p _),
    port7, Draw.expect_bind, Draw.expect]
  cases p <;> rfl

def arg6 (q : Pair (Local6 n)) := (q.1.x + q.2.x).toInt
def arg7 (q : Pair (Local7 n)) := (q.1.x + q.2.x).toInt

def value6 (q : Pair (Local6 g.bits)) :=
  let x := arg6 q
  let s := cate2 g.h x
  select6 (q.1.left + q.2.left).toInt (encoded a b x)
    (q.1.right + q.2.right).toInt s.1 s.2

/-- Keep the modular input conversion explicit. An unadjusted negation
of the smallest signed input can wrap before the table is evaluated. -/
def value7 (odd fold : Bool) (q : Pair (Local7 g.bits)) :=
  evaluate7 odd fold g.h (fun u => encoded a b (BitVec.ofInt g.bits u).toInt)
    (arg7 q) (q.1.outer + q.2.outer).toInt

theorem eval6 (p : Bool) (q : Pair (Local6 g.bits)) :
    (service6 a b p q).All fun z => join z.1 = BitVec.ofInt g.bits (value6 a b q) := by
  have he : target6 g.h (core a b) q = BitVec.ofInt g.bits (value6 a b q) := by
    simp only [target6, core, value6, arg6, alg6_correct]
    split
    · rw [BitVec.ofInt_toInt]
    · split
      · rfl
      · rw [BitVec.ofInt_toInt]
  rw [← he]
  exact (accepted6 a b).correct p q

theorem eval7 (odd fold p : Bool) (q : Pair (Local7 g.bits)) :
    (service7 a b odd fold p q).All fun z =>
      join z.1 = BitVec.ofInt g.bits (value7 a b odd fold q) := by
  have he : target7 g.h odd fold (core a b) q = BitVec.ofInt g.bits (value7 a b odd fold q) := by
    simp only [target7, core, value7, arg7, alg7_correct, signedOutput]
    split <;> split <;> simp only [BitVec.ofInt_neg, BitVec.ofInt_toInt]
  rw [← he]
  exact (accepted7 a b odd fold).correct p q

/-- The entire output error interval fits the signed result word. -/
def Fits (g : Grid) (y : Int) (e : Nat) : Prop :=
  -2^(g.bits-1) ≤ y - e ∧ y + e < 2^(g.bits-1)

private theorem lift_error {d : Draw (Words g.bits × A)} {v y : Int} {e : Nat}
    (ok : d.All fun z => join z.1 = BitVec.ofInt g.bits v)
    (fit : Fits g y e) (err : (v-y).natAbs ≤ e) :
    d.All fun z => ((join z.1).toInt - y).natAbs ≤ e := by
  unfold Fits at fit
  induction d with
  | coin _ _ hl hr => exact ⟨hl ok.1, hr ok.2⟩
  | pure z =>
    simp only [Draw.All] at ok ⊢
    rw [ok, BitVec.toInt_ofInt_eq_self
      (Nat.lt_of_le_of_lt (Nat.zero_le g.h) g.hw) (by omega) (by omega)]
    exact err

variable {target : Int → Int} {ε : Nat} {ps : List Config}
  (choice : choose g target ε ps = some c)

def fitted := Affine.fitted choice (fun _ => .pure b)

theorem fitted6_error (grid : g.negative = true) (p : Bool) (q : Pair (Local6 g.bits))
    (el er : Nat)
    (lo : arg6 q < -2^g.h → ((q.1.left + q.2.left).toInt - target (arg6 q)).natAbs ≤ el)
    (hi : 0 ≤ arg6 q → ((q.1.right + q.2.right).toInt - target (arg6 q)).natAbs ≤ er)
    (fit : Fits g (target (arg6 q)) (max (ε+1) (max el er))) :
    (service6 (fitted b choice) b p q).All fun z =>
      ((join z.1).toInt - target (arg6 q)).natAbs ≤ max (ε+1) (max el er) := by
  apply lift_error (eval6 _ _ _ _) fit
  exact EndToEnd.alg6_bound choice grid (fun _ => Affine.delta b) (arg6 q)
    _ _ el er (by cases b <;> decide) lo hi

/-- Adjusted folding keeps every input representable, including the lower
endpoint. A one-ULP input shift still requires a target jump bound. -/
theorem fitted7_error (grid : g.negative = false) (odd p : Bool) (q : Pair (Local7 g.bits))
    (tail jump : Nat)
    (parity : target (arg7 q) = signedOutput odd (arg7 q) (target (foldInput false (arg7 q))))
    (adjacent : -2^g.h ≤ arg7 q → arg7 q < 0 →
      (target (-(arg7 q)-1) - target (-(arg7 q))).natAbs ≤ jump)
    (outside : ¬(-2^g.h ≤ arg7 q ∧ arg7 q < 2^g.h) →
      ((q.1.outer + q.2.outer).toInt - target (foldInput false (arg7 q))).natAbs ≤ tail)
    (fit : Fits g (target (arg7 q)) (max tail (ε+1+jump))) :
    (service7 (fitted b choice) b odd true p q).All fun z =>
      ((join z.1).toInt - target (arg7 q)).natAbs ≤ max tail (ε+1+jump) := by
  apply lift_error (eval7 _ _ _ _ _ _) fit
  have he (n : Nat) (hn : 0 < n) (x : W n) :
      (BitVec.ofInt n (foldInput true x.toInt)).toInt = foldInput true x.toInt := by
    cases n with
    | zero => omega
    | succ => exact alg7_fold_word x
  have h := EndToEnd.alg7_bound choice grid (fun _ => Affine.delta b) odd true (arg7 q)
    (q.1.outer + q.2.outer).toInt tail jump parity (by cases b <;> decide)
    (fun _ => adjacent) (by intro h; contradiction) outside
  rw [alg7_correct] at h
  rw [value7, alg7_correct, arg7, he _ (Nat.lt_of_le_of_lt (Nat.zero_le g.h) g.hw)]
  exact h

end Study.SEAF.Combined
