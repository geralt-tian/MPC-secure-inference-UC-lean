import MpcUC.SeafIntervalPorts

/-! Substitute the verified Algorithm 2 into the category tests. Both
instances retain the specification that withholds local outputs until delivery. -/
set_option autoImplicit false
namespace Study.SEAF.Intervals
open PortUC

variable {k h : Nat}

private theorem request_eq (p : Bool) (s : SmallPair k) :
    idealPort p (request s) = testPort p pairSample pairEmit s := by
  cases p <;> rfl

/-- Algorithm 2 applied to the reduced shares, with both of its ideal calls. -/
def drelu (k : Nat) (p : Bool) : Port (SmallPair k) Outputs Early Late :=
  fun s => realPort p (request s)

theorem drelu_law (k : Nat) (p : Bool) :
    LocalLaw (drelu k p) (testPort p pairSample pairEmit) (simulate p) := by
  intro s f
  rw [← request_eq]
  exact certified p (request s) f

def alg3_expanded (k h : Nat) (p : Bool) :=
  chain (trPort k h id p) (fun _ s => s) (drelu k p)

theorem alg3_expanded_accepted (k h : Nat) :
    Certified (pairSpec k h) (alg3_expanded k h) := by
  constructor
  intro p
  have ho := alg3_law k h p
  unfold pairPort testHybrid at ho
  have hl := ho.chain (LocalLaw.identity _) (drelu_law k p)
  exact hl.delay ((tr_split (k := k) (h := h) id pairEmit p).chain
    [(false,false),(false,true),(true,false),(true,true)] (false,false)
    (by rintro ⟨a,b⟩; cases a <;> cases b <;> decide) _ _)

/-- Algorithm 4 also calls Zero on exactly the same TR shares. -/
def dreluZero (k : Nat) (p : Bool) :
    Port (SmallPair k) (Pair Triple) (Early × Late) (Reduced k × Bool) := fun s =>
  (drelu k p s).bind fun z => (zeroSample s).bind fun v =>
    .pure (appendBit z.1 v, z.2, (atParty p s, atParty p v))

def dreluZeroSim (k : Nat) (p : Bool) (l : Reduced k × Triple) :
    Draw ((Early × Late) × (Reduced k × Bool)) :=
  (simulate p (pairEmit l.1 (l.2.1, l.2.2.1))).bind fun v =>
    .pure (v, (l.1, l.2.2.2))

theorem dreluZero_law (k : Nat) (p : Bool) :
    LocalLaw (dreluZero k p) (testPort p tripleSample Prod.mk) (dreluZeroSim k p) := by
  intro s f
  simp only [dreluZero, Draw.expect_bind, Draw.expect]
  rw [drelu_law k p s]
  simp only [testPort, tripleSample, dreluZeroSim, Draw.expect_bind, Draw.expect]
  apply Draw.congr
  intro o
  cases p <;> exact Draw.exchange _ _ _

def alg4_expanded (k h : Nat) (p : Bool) :=
  chain (trPort k h id p) (fun _ s => s) (dreluZero k p)

theorem alg4_expanded_accepted (k h : Nat) :
    Certified (tripleSpec k h) (alg4_expanded k h) := by
  constructor
  intro p
  have ho := alg4_law k h p
  unfold triplePort testHybrid at ho
  have hl := ho.chain (LocalLaw.identity _) (dreluZero_law k p)
  exact hl.delay ((tr_split (k := k) (h := h) (B := Triple) id Prod.mk p).chain
    tapes (false,false,false) tapes_uniform.2 _ _)

end Study.SEAF.Intervals
