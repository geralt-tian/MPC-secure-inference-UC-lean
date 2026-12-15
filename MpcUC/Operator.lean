import MpcUC.Correctness
import MpcUC.Routes
import MpcUC.Stages

/-!
An application chooses the ideal specification independently of any backend.
A backend must refine that same specification for both choices of the static
observer. Correct reconstruction is a theorem about all its possible outputs.
-/
set_option autoImplicit false
namespace PortUC

/-- The reference service, its arithmetic meaning, and two checks on that
service. Changing the observer must not change the pair of output shares. -/
structure Spec (Q O I J : Type) where
  ideal : Bool → Port Q O I J
  post : Q → O → Prop
  sound : ∀ p, Correct (ideal p) post
  stable : ∀ p p', SameOutput (ideal p) (ideal p')

variable {Q O E T I J Q' O' E' T' I' J' A B : Type}

/-- This constructor separates output sampling from disclosure. Review the
two projections as part of the specification. The release function can only
use their values, not the entire request, output, or private randomness. -/
def Spec.ofShares (sample : Q → Draw O) (post : Q → O → Prop)
    (ok : ∀ q, (sample q).All (post q))
    (localInput : Bool → Q → A) (localOutput : Bool → O → B)
    (release : Bool → A → B → I × J) : Spec Q O I J where
  ideal p q := (sample q).bind fun o =>
    .pure (o, release p (localInput p q) (localOutput p o))
  post := post
  sound := by
    intro p q
    simp only [Draw.all_bind, Draw.All]
    exact ok q
  stable := by
    intro p p' q f
    simp only [Draw.expect_bind, Draw.expect]

def routedPost (a : Q → O → Prop) (b : Q' → O' → Prop) :
    Q ⊕ Q' → O ⊕ O' → Prop
  | .inl q, .inl o => a q o
  | .inr q, .inr o => b q o
  | _, _ => False

def Spec.route (a : Spec Q O I J) (b : Spec Q' O' I' J') :
    Spec (Q ⊕ Q') (O ⊕ O') (I ⊕ I') (J ⊕ J') where
  ideal p := PortUC.route (a.ideal p) (b.ideal p)
  post := routedPost a.post b.post
  sound := by
    intro p q
    cases q with
    | inl q =>
      simp only [PortUC.route, Draw.all_bind, Draw.All, routedPost]
      exact a.sound p q
    | inr q =>
      simp only [PortUC.route, Draw.all_bind, Draw.All, routedPost]
      exact b.sound p q
  stable := by
    intro p p' q f
    cases q with
    | inl q =>
      simp only [PortUC.route, Draw.expect_bind, Draw.expect]
      exact a.stable p p' q (fun o => f (.inl o))
    | inr q =>
      simp only [PortUC.route, Draw.expect_bind, Draw.expect]
      exact b.stable p p' q (fun o => f (.inr o))

/-- A certificate is indexed by a fixed ideal service and implementation.
It requires a composable step simulation for both parties. -/
structure Certified (spec : Spec Q O I J) (P : Bool → Port Q O E T) : Prop where
  refines : ∀ p, Refines (P p) (spec.ideal p)

variable {a : Spec Q O I J} {b : Spec Q' O' I' J'}
         {P : Bool → Port Q O E T} {P' : Bool → Port Q' O' E' T'}

theorem Certified.uc (c : Certified a P) (p : Bool) :
    Emulates (P p) (a.ideal p) := (c.refines p).uc

theorem Certified.correct (c : Certified a P) (p : Bool) :
    Correct (P p) a.post := (c.refines p).correct (a.sound p)

theorem Certified.stable (c : Certified a P) (p p' : Bool) :
    SameOutput (P p) (P p') :=
  (c.refines p).sameOutput.trans
    ((a.stable p p').trans (c.refines p').sameOutput.symm)

/-- Pairing can be iterated. It does not quantify over the observer twice. -/
theorem Certified.route (c : Certified a P) (d : Certified b P') :
    Certified (a.route b) (fun p => PortUC.route (P p) (P' p)) :=
  ⟨fun p => (c.refines p).route (d.refines p)⟩

/-- A new service can be replaced while another, possibly uncertified
service keeps running. This does not certify the other service. -/
theorem Certified.replaceLeft (c : Certified a P) (other : Port Q' O' E' T') (p : Bool) :
    Emulates (PortUC.route (P p) other) (PortUC.route (a.ideal p) other) :=
  ((c.refines p).route (Refines.refl other)).uc

theorem Certified.replaceRight (c : Certified a P) (other : Port Q' O' E' T') (p : Bool) :
    Emulates (PortUC.route other (P p)) (PortUC.route other (a.ideal p)) :=
  ((Refines.refl other).route (c.refines p)).uc

/-- Identity implementation for an ideal subcall left unexpanded. -/
theorem LocalLaw.identity (F : Port Q O I Unit) :
    LocalLaw F F (fun i => .pure (i, ())) := by
  intro q f
  apply Draw.congr
  intro z
  rfl

end PortUC
