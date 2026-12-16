import MpcUC.Authoring

/-!
# Independent subcalls inside one staged operator

The two projections may be correlated inputs. Each subcall uses independent
coins. We retain both transcripts and both pairs of shares, observing the
same party throughout. Neither subcall can be scheduled independently.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged.Parallel
open Contract (own)

variable {A B C D E T U V : Type}

def left (x : (A × B) × (A × B)) := (x.1.1,x.2.1)
def right (x : (A × B) × (A × B)) := (x.1.2,x.2.2)
def pair (x : A × A) (y : B × B) := ((x.1,y.1),(x.2,y.2))

theorem own_pair (p : Bool) (x : A × A) (y : B × B) :
    own p (pair x y) = (own p x,own p y) := by cases p <;> rfl

private theorem liftAll {d : Draw A} {P Q : A → Prop} (h : d.All P)
    (k : ∀ x, P x → Q x) : d.All Q := by
  induction d with
  | pure x => exact k x h
  | coin _ _ l r => exact ⟨l h.1,r h.2⟩

def contract (a : Contract A (A × A) B) (b : Contract C (C × C) D) :
    Contract (A × C) ((A × C) × (A × C)) (B × D) where
  inputs := Inputs.pair (A × C)
  sample q := (a.sample (left q)).bind fun u =>
    (b.sample (right q)).bind fun v => .pure (pair u v)
  post q o := a.post (left q) (left o) ∧ b.post (right q) (right o)
  sound := by
    intro q
    simp only [Draw.all_bind, Draw.All]
    apply liftAll (a.sound (left q))
    intro u hu
    apply liftAll (b.sound (right q))
    exact fun v hv => ⟨hu,hv⟩

def real (P : Bool → Port (A × A) (B × B) E T) (Q : Bool → Port (C × C) (D × D) U V)
    (p : Bool) : Port ((A × C) × (A × C)) ((B × D) × (B × D)) (E × U) (T × V) := fun q =>
  (P p (left q)).bind fun x => (Q p (right q)).bind fun y =>
    .pure (pair x.1 y.1, (x.2.1,y.2.1), (x.2.2,y.2.2))

def plan (s : Bool → A → Draw (E × (B → T))) (t : Bool → C → Draw (U × (D → V)))
    (p : Bool) (i : A × C) :=
  (s p i.1).bind fun g => (t p i.2).bind fun h =>
    Draw.pure ((g.1,h.1), fun z : B × D => (g.2 z.1,h.2 z.2))

variable {a : Contract A (A × A) B} {b : Contract C (C × C) D}

theorem joint {P : Bool → Port (A × A) (B × B) E T} {Q : Bool → Port (C × C) (D × D) U V}
    {s : Bool → A → Draw (E × (B → T))} {t : Bool → C → Draw (U × (D → V))}
    (ha : a.Matches P s) (hb : b.Matches Q t)
    (da : a.inputs = Inputs.pair A) (db : b.inputs = Inputs.pair C) :
    (contract a b).Matches (real P Q) (plan s t) := by
  intro p q f
  have l : a.inputs.localInput p (left q) = ((Inputs.pair (A × C)).localInput p q).1 := by
    rw [da]
    cases p <;> rfl
  have r : b.inputs.localInput p (right q) = ((Inputs.pair (A × C)).localInput p q).2 := by
    rw [db]
    cases p <;> rfl
  simp only [contract, real, plan, Draw.expect_bind, Draw.expect, ha p, hb p, l, r, own_pair]
  apply Draw.congr
  intro u
  exact Draw.exchange _ _ _

def independent (x : Draw B) (y : Draw D) :=
  x.bind fun u => y.bind fun v => Draw.pure (u,v)

theorem marginal {x : Draw B} {y : Draw D}
    (ha : ∀ p q (f : B → Rat), (a.sample q).expect (fun v => f (own p v)) = x.expect f)
    (hb : ∀ p q (f : D → Rat), (b.sample q).expect (fun v => f (own p v)) = y.expect f)
    (p : Bool) (q : (A × C) × (A × C)) (f : B × D → Rat) :
    ((contract a b).sample q).expect (fun v => f (own p v)) =
      (independent x y).expect f := by
  simp only [contract, independent, Draw.expect_bind, Draw.expect, own_pair]
  have h (v : B × B) := hb p (right q) (fun z => f (own p v,z))
  simp only [h]
  exact ha p (left q) (fun z => y.expect (fun t => f (z,t)))

end PortUC.Bridge.Staged.Parallel
