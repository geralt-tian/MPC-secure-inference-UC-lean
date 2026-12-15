import Std

/-!
An exact, finite fair-coin semantics for two-phase protocols.
No external library or added axioms. A kernel samples fresh coins at each call.
-/
set_option autoImplicit false

namespace PortUC

inductive Draw (α : Type) where
  | pure (a : α)
  | coin (left right : Draw α)

variable {α β : Type}

def Draw.expect (d : Draw α) (f : α → Rat) : Rat :=
  match d with
  | .pure a => f a
  | .coin l r => (l.expect f + r.expect f) / 2

def Draw.bind (d : Draw α) (k : α → Draw β) : Draw β :=
  match d with
  | .pure a => k a
  | .coin l r => .coin (l.bind k) (r.bind k)

@[simp] theorem Draw.expect_bind (d : Draw α) (k : α → Draw β) (f : β → Rat) :
    (d.bind k).expect f = d.expect (fun a => (k a).expect f) := by
  induction d <;> simp [Draw.bind, Draw.expect, *]

theorem Draw.congr (d : Draw α) {f g : α → Rat} (h : ∀ a, f a = g a) :
    d.expect f = d.expect g := congrArg _ (funext h)

theorem perm_sum {xs ys : List α} (h : xs.Perm ys) (f : α → Rat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Input from the caller, caller output, early observation and late observation.
The two observation types determine what the adversary may see at each activation. -/
abbrev Port (Q O E T : Type) := Q → Draw (O × E × T)

/-- An ideal port releases only L to the simulator on activation. The simulator
is fixed across calls and cannot inspect Q or O. A late ideal tick carries Unit. -/
def LocalLaw {Q O E T L : Type} (P : Port Q O E T) (F : Port Q O L Unit)
    (sim : L → Draw (E × T)) : Prop :=
  ∀ (q : Q) (f : O × E × T → Rat),
    (P q).expect f = (F q).expect fun z => (sim z.2.1).expect fun v => f (z.1, v)

end PortUC
