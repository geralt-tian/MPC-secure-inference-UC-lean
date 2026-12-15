import Mathlib.Data.Finset.Basic
import MpcUC.LocalLaw

/-!
A state kernel relates two servers with private party ports. The simulator
can see only a network reply, together with the public command and its own
memory. The kernel is proof data. Neither server can inspect it.
-/
set_option autoImplicit false
namespace PortUC.Bridge

structure Server (A B N R X : Type) where
  init : Finset (Fin 2) → X
  party : Fin 2 → A → X → Option B × X
  net : N → X → Draw (R × X)

structure Translator (N L R M : Type) where
  init : M
  step : N → L → M → Draw (R × M)

variable {A B N R L X Y M : Type}

/-- Only the network port runs the translator. No observer sees the
other party's direct reply. An online kernel can leave a late value
unresolved until its corresponding ideal disclosure arrives. -/
structure Coupling (P : Server A B N R X) (F : Server A B N L Y)
    (D : Translator N L R M) (K : M → Y → Draw X) : Prop where
  init : ∀ C, K D.init (F.init C) = .pure (P.init C)
  party : ∀ i a m y (f : Option B × X → Rat),
    (K m y).expect (fun x => f (P.party i a x)) =
      (K m (F.party i a y).2).expect fun x => f ((F.party i a y).1,x)
  net : ∀ b m y (f : R × X → Rat),
    (K m y).expect (fun x => (P.net b x).expect f) =
      (F.net b y).expect fun z => (D.step b z.1 m).expect fun v =>
        (K v.2 z.2).expect fun x => f (v.1,x)

end PortUC.Bridge
