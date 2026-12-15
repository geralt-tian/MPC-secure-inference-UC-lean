import MpcUC.GeoLiftPort

/-!
GEO Algorithm 1, including the small-B loop. Each product in that loop
uses a fresh two-bit mask and one ideal OT. All but the final OT are
observed at activation. The final OT is disclosed with the output.
-/
set_option autoImplicit false
namespace Study.GEO.Algorithm1
open PortUC Compare

abbrev Word := BitVec 2
abbrev Trace := List Lift.Log

def small (H B : Int) : Prop := 8 * B < 3 * (2 * H)
instance (H B : Int) : Decidable (small H B) := inferInstanceAs (Decidable (8 * B < 3 * (2 * H)))

def count (H B : Int) := modulus H / gapSize H B

theorem count_bounds (q : Request) (h : small q.H q.B) :
    1 ≤ count q.H q.B ∧ count q.H q.B ≤ 3 := by
  unfold small at h
  have := q.hB
  have hn : 0 < gapSize q.H q.B := by unfold gapSize; omega
  constructor
  · exact Nat.div_pos (by unfold modulus gapSize; omega) hn
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    unfold modulus gapSize
    omega

def arg (p : Bool) (l : StartLeak) (i : Nat) : Bool :=
  let z := (cmpArg l.H l.B p l.input).toNat
  let A := gapSize l.H l.B
  if p then decide (i < z / A) else decide ((modulus l.H - z) / A = i)

def localInput (p : Bool) (q : Request) : StartLeak :=
  ⟨q.H, q.B, atParty p (q.a, q.b)⟩

def total (q : Request) (k : Nat) : Word :=
  let A := gapSize q.H q.B
  BitVec.ofNat 2 (bitMulSum ((modulus q.H - u q) / A) (q.b.toNat / A) k)

def term (q : Request) (k : Nat) : Word :=
  Lift.value (arg false (localInput false q) k) (arg true (localInput true q) k)

theorem total_succ (q : Request) (k : Nat) : total q (k+1) = total q k + term q k := by
  simp only [total, bitMulSum, BitVec.ofNat_add, term, arg, localInput, atParty,
    Lift.value, u, cmpArg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

theorem total_correct (q : Request) (h : small q.H q.B) :
    total q (count q.H q.B) + delta q.B q.a = BitVec.ofInt 2 (mw q.H q.a q.b) := by
  rw [← algorithm1_correct]
  unfold small at h
  simp only [algorithm1, h, ↓reduceIte, BitVec.ofInt_add, BitVec.ofInt_natCast, total, count, delta]
  split <;> rfl

/-- Keep both partial sums. No reconstruction occurs during execution. -/
def step (p : Bool) (q : Request) (k : Nat) (s : Outputs × Trace) (m : Word) :
    Outputs × Trace :=
  let t := Lift.transfer (arg false (localInput false q) k) (arg true (localInput true q) k) m
  let entry := Lift.log p (arg p (localInput p q) k) (atParty p (m, t))
  ((s.1.1 + m, s.1.2 + t), s.2 ++ [entry])

def loop (p : Bool) (q : Request) : Nat → Draw (Outputs × Trace)
  | 0 => .pure ((0, 0), [])
  | k+1 => (loop p q k).bind fun s => (uniform 2).bind fun m => .pure (step p q k s m)

theorem loop_correct (p : Bool) (q : Request) (k : Nat) :
    (loop p q k).All (fun s => s.1.1 + s.1.2 = total q k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [loop, Draw.all_bind, Draw.All, step, Lift.transfer_correct, total_succ]
    suffices ∀ d : Draw (Outputs × Trace), d.All (fun s => s.1.1 + s.1.2 = total q k) →
        d.All (fun s => (uniform 2).All (fun m =>
          s.1.1 + m + (s.1.2 + (term q k - m)) = total q k + term q k)) from this _ ih
    intro d hd
    induction d with
    | pure s =>
      have he : s.1.1 + s.1.2 = total q k := hd
      have good (m : Word) : s.1.1 + m + (s.1.2 + (term q k - m)) = total q k + term q k := by
        rw [← he]; grind
      exact ⟨⟨good _, good _⟩, ⟨good _, good _⟩⟩
    | coin _ _ hl hr => exact ⟨hl hd.1, hr hd.2⟩

def simLoop (p : Bool) (l : StartLeak) : Nat → Draw (Word × Trace)
  | 0 => .pure (0, [])
  | k+1 => (simLoop p l k).bind fun s => (uniform 2).bind fun m =>
      .pure (s.1 + m, s.2 ++ [Lift.log p (arg p l k) m])

/-- Every local reply is uniform, even conditional on the preceding transcript. -/
theorem loop_law (p : Bool) (q : Request) (k : Nat) (f : Word × Trace → Rat) :
    (loop p q k).expect (fun s => f (atParty p s.1, s.2)) =
    (simLoop p (localInput p q) k).expect f := by
  induction k generalizing f with
  | zero => cases p <;> rfl
  | succ k ih =>
    simp only [loop, simLoop, Draw.expect_bind, Draw.expect]
    rw [← ih]
    apply Draw.congr
    intro s
    cases p
    · rfl
    · simp only [step, atParty, ↓reduceIte, Lift.transfer_correct]
      exact uniform_sub (term q k) fun r => f (s.1.2 + r,
        s.2 ++ [Lift.log true (arg true (localInput true q) k) r])

abbrev First := StartLeak × Word × Trace
abbrev Last := Lift.Log × Word

private def prior (H B : Int) := count H B - 1

def final (p : Bool) (q : Request) (k : Nat) (s : Outputs × Trace) (m : Word) :
    Outputs × First × Last :=
  let t := Lift.transfer (arg false (localInput false q) k) (arg true (localInput true q) k) m
  let o := (s.1.1 + m + delta q.B q.a, s.1.2 + t)
  let l := localInput p q
  (o, (l, atParty p s.1, s.2), (Lift.log p (arg p l k) (atParty p (m,t)), atParty p o))

def finish (p : Bool) (l : StartLeak) (s : Word × Trace) (o : Word) : Last :=
  let r := o - s.1 - (if p then 0 else delta l.B l.input)
  (Lift.log p (arg p l (prior l.H l.B)) r, o)

def bitPort (p : Bool) : Port Request Outputs First Last := fun q =>
  let k := prior q.H q.B
  (loop p q k).bind fun s => (uniform 2).bind fun m => .pure (final p q k s m)

def bitSim (p : Bool) (l : Leak) : Draw (First × Last) :=
  let w : StartLeak := ⟨l.H, l.B, l.input⟩
  (simLoop p w (prior l.H l.B)).bind fun s => .pure ((w, s), finish p w s l.out)

def bitPlan (p : Bool) (l : StartLeak) : Draw (First × (Word → Last)) :=
  (simLoop p l (prior l.H l.B)).bind fun s => .pure ((l, s), finish p l s)

theorem bit_causal (p : Bool) : SplitLaw (bitSim p) cut (bitPlan p) := by
  intro l f
  simp only [bitSim, bitPlan, cut, Draw.expect_bind, Draw.expect]

private def idealOutcome (p : Bool) (q : Request) (x : Word) (s : Word × Trace) :
    Outputs × First × Last :=
  let o := (x, BitVec.ofInt 2 (mw q.H q.a q.b) - x)
  let l := localInput p q
  (o, (l, s), finish p l s (atParty p o))

private theorem paired (p : Bool) (q : Request) (h : small q.H q.B)
    (s : Outputs × Trace) (hs : s.1.1 + s.1.2 = total q (prior q.H q.B)) (m : Word) :
    final p q (prior q.H q.B) s m = idealOutcome p q
      (m + (s.1.1 + delta q.B q.a)) (atParty p s.1, s.2) := by
  let k := prior q.H q.B
  have hk : k + 1 = count q.H q.B := by
    have := count_bounds q h; unfold k prior; omega
  have he := total_correct q h
  rw [← hk, total_succ, ← hs] at he
  have left : s.1.1 + m + delta q.B q.a = m + (s.1.1 + delta q.B q.a) := by grind
  have right : s.1.2 + (term q k - m) = BitVec.ofInt 2 (mw q.H q.a q.b) -
      (m + (s.1.1 + delta q.B q.a)) := by rw [← he]; grind
  simp only [final, idealOutcome, Lift.transfer_correct]
  unfold term at right
  rw [← right, ← left]
  cases p
  · have e : s.1.1 + m + delta q.B q.a - s.1.1 - delta q.B q.a = m := by grind
    simp only [finish, localInput, atParty, Bool.false_eq_true, ↓reduceIte, e]
    rfl
  · have e (x : Word) : s.1.2 + x - s.1.2 - 0 = x := by grind
    simp only [finish, localInput, atParty, ↓reduceIte]
    rw [e]

private theorem on_support {α : Type} {d : Draw α} {P : α → Prop} (h : d.All P)
    {f g : α → Rat} (eq : ∀ a, P a → f a = g a) : d.expect f = d.expect g := by
  induction d with
  | pure a => exact eq a h
  | coin _ _ hl hr => simp only [Draw.expect, hl h.1, hr h.2]

theorem bit_law (p : Bool) (q : Request) (h : small q.H q.B)
    (f : Outputs × First × Last → Rat) :
    (bitPort p q).expect f = (idealPort p q).expect fun z =>
      (bitSim p z.2.1).expect fun v => f (z.1, v) := by
  let k := prior q.H q.B
  let score := fun x s => f (idealOutcome p q x s)
  simp only [bitPort, Draw.expect_bind, Draw.expect]
  calc
    _ = (loop p q k).expect (fun s => (uniform 2).expect fun x =>
          score x (atParty p s.1, s.2)) := by
      apply on_support (loop_correct p q k)
      intro s hs
      simp only [paired p q h s hs]
      exact uniform_add (s.1.1 + delta q.B q.a) fun x => score x (atParty p s.1, s.2)
    _ = (uniform 2).expect (fun x => (loop p q k).expect fun s =>
          score x (atParty p s.1, s.2)) :=
      Draw.exchange (loop p q k) (uniform 2) (fun s x => score x (atParty p s.1, s.2))
    _ = (uniform 2).expect (fun x => (simLoop p (localInput p q) k).expect (score x)) :=
      Draw.congr _ fun x => loop_law p q k (score x)
    _ = _ := by
      simp only [bitSim, Draw.expect_bind, Draw.expect]
      rfl

abbrev LargeEarly := Compare.View × Unit
abbrev LargeLate := OT.View × Unit
abbrev Begin := First ⊕ LargeEarly
abbrev EndView := Last ⊕ LargeLate

def largeSim (p : Bool) :=
  chainSim (Study.GEO.simulate p) (Compare.simulate p) (OT.simulate p)

def largePlan (p : Bool) := chainPlan [0,1,2,3] 0 (Study.GEO.plan p)
  (Compare.simulate p) (OT.simulate p)

theorem large_causal (p : Bool) : SplitLaw (largeSim p) cut (largePlan p) :=
  (Study.GEO.causal p).chain [0,1,2,3] 0 (by decide) (Compare.simulate p) (OT.simulate p)

theorem large_law (p : Bool) : LocalLaw (Compare.service p) (idealPort p) (largeSim p) :=
  (hybrid_certified p).chain (Compare.certified p) (OT.certified p)

/-- The threshold is public. The caller receives only the two arithmetic shares. -/
def service (p : Bool) : Port Request Outputs Begin EndView := fun q =>
  if small q.H q.B then
    (bitPort p q).bind fun z => .pure (z.1, .inl z.2.1, .inl z.2.2)
  else (Compare.service p q).bind fun z => .pure (z.1, .inr z.2.1, .inr z.2.2)

def simulate (p : Bool) (l : Leak) : Draw (Begin × EndView) :=
  if small l.H l.B then (bitSim p l).bind fun z => .pure (.inl z.1, .inl z.2)
  else (largeSim p l).bind fun z => .pure (.inr z.1, .inr z.2)

def plan (p : Bool) (l : StartLeak) : Draw (Begin × (Word → EndView)) :=
  if small l.H l.B then (bitPlan p l).bind fun z => .pure (.inl z.1, fun o => .inl (z.2 o))
  else (largePlan p l).bind fun z => .pure (.inr z.1, fun o => .inr (z.2 o))

theorem causal (p : Bool) : SplitLaw (simulate p) cut (plan p) := by
  intro l f
  by_cases h : small l.H l.B
  · simpa only [simulate, plan, cut, h, ↓reduceIte, Draw.expect_bind, Draw.expect]
      using bit_causal p l (fun z => f (.inl z.1, .inl z.2))
  · simpa only [simulate, plan, cut, h, ↓reduceIte, Draw.expect_bind, Draw.expect]
      using large_causal p l (fun z => f (.inr z.1, .inr z.2))

theorem certified (p : Bool) : LocalLaw (service p) (idealPort p) (simulate p) := by
  intro q f
  have form : idealPort p q = (uniform 2).bind fun m =>
      let o := (m, BitVec.ofInt 2 (mw q.H q.a q.b) - m)
      .pure (o, ⟨q.H, q.B, atParty p (q.a, q.b), atParty p o⟩, ()) := by rfl
  by_cases h : small q.H q.B
  · simpa only [service, simulate, form, h, ↓reduceIte, Draw.expect_bind, Draw.expect]
      using bit_law p q h (fun z => f (z.1, .inl z.2.1, .inl z.2.2))
  · simpa only [service, simulate, form, h, ↓reduceIte, Draw.expect_bind, Draw.expect]
      using large_law p q (fun z => f (z.1, .inr z.2.1, .inr z.2.2))

theorem accepted : Certified spec service :=
  ⟨fun p => (certified p).delay (causal p)⟩

end Study.GEO.Algorithm1
