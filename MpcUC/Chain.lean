import MpcUC.LocalLaw

/-!
Sequential composition for two ideal calls. The second input may depend on
the first output. A call's internal transcript is observed as a single block.
No independence of the two inputs or of the two output values is assumed.
-/
set_option autoImplicit false
namespace PortUC

variable {α β : Type}

private theorem average (d : Draw α) (f g : α → Rat) :
    d.expect (fun x => (f x + g x) / 2) = (d.expect f + d.expect g) / 2 := by
  induction d with
  | pure => rfl
  | coin l r hl hr =>
    simp only [Draw.expect, hl, hr]
    grind

theorem Draw.exchange (a : Draw α) (b : Draw β) (f : α → β → Rat) :
    (a.expect fun x => b.expect (f x)) = (b.expect fun y => a.expect fun x => f x y) := by
  induction a with
  | pure => rfl
  | coin l r hl hr =>
    simp only [Draw.expect, hl, hr]
    exact (average b (fun y => l.expect fun x => f x y)
      (fun y => r.expect fun x => f x y)).symm

variable {Q M N O E T E' T' L L' K : Type}

/-- The real operator has a stage boundary between the two subprotocols.
The caller gets only the final output, never the intermediate value M. -/
def chain (P : Port Q M E T) (next : Q → M → N) (P' : Port N O E' T') :
    Port Q O (E × T) (E' × T') := fun q =>
  (P q).bind fun x => (P' (next q x.1)).bind fun y =>
    .pure (y.1, x.2, y.2)

/-- Exactly the view of the two ideal calls, with the unit ticks erased. -/
def hybrid (F : Port Q M L Unit) (next : Q → M → N) (G : Port N O L' Unit) :
    Port Q O L L' := fun q =>
  (F q).bind fun x => (G (next q x.1)).bind fun y =>
    .pure (y.1, x.2.1, y.2.1)

def chainSim (outer : K → Draw (L × L'))
    (first : L → Draw (E × T)) (second : L' → Draw (E' × T')) :
    K → Draw ((E × T) × (E' × T')) := fun k =>
  (outer k).bind fun x => (first x.1).bind fun a => (second x.2).bind fun b =>
    .pure (a, b)

/-- A simulator for the outer hybrid plus two local certificates suffices.
The final simulator receives only K, never the intermediate outputs or
intermediate leakage from the ideal service. -/
theorem LocalLaw.chain
    {P : Port Q M E T} {P' : Port N O E' T'} {F : Port Q M L Unit}
    {G : Port N O L' Unit} {H : Port Q O K Unit} {next : Q → M → N}
    {first : L → Draw (E × T)} {second : L' → Draw (E' × T')}
    {outer : K → Draw (L × L')}
    (ho : LocalLaw (hybrid F next G) H outer)
    (ha : LocalLaw P F first) (hb : LocalLaw P' G second) :
    LocalLaw (PortUC.chain P next P') H (chainSim outer first second) := by
  intro q f
  let score := fun z : O × L × L' =>
    (first z.2.1).expect fun a => (second z.2.2).expect fun b => f (z.1, a, b)
  have h := ho q score
  simp only [PortUC.chain, hybrid, chainSim, Draw.expect_bind, Draw.expect, score] at h ⊢
  rw [← h, ha q]
  apply Draw.congr
  intro x
  simp only [hb (next q x.1)]
  exact Draw.exchange (first x.2.1) (G (next q x.1)) (fun a y => (second y.2.1).expect fun b => f (y.1, a, b))

end PortUC
