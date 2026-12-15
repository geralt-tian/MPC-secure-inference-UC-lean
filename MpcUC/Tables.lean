import MpcUC.LocalLaw

/-! Sampling responses in advance for a one-shot late query. -/

set_option autoImplicit false
namespace PortUC

variable {J α : Type} [DecidableEq J]

theorem Draw.expect_const (x : Draw α) (c : Rat) : x.expect (fun _ => c) = c := by
  induction x with
  | pure => rfl
  | coin _ _ hl hr =>
    rw [Draw.expect, hl, hr]
    grind

/-- Sample a fresh response per list entry. The first occurrence takes
precedence on duplicates. Unlisted keys share one fallback sample. -/
def tableDraw (js : List J) (d : J → Draw α) (fallback : J) : Draw (J → α) :=
  match js with
  | [] => (d fallback).bind fun x => .pure fun _ => x
  | i :: rest => (d i).bind fun x => (tableDraw rest d fallback).bind fun tab =>
      .pure fun j => if j = i then x else tab j

/-- For any listed key, one lookup has the law of a fresh response. -/
theorem table_marginal (js : List J) (d : J → Draw α) (fallback j : J)
    (hj : j ∈ js) (f : α → Rat) :
    (tableDraw js d fallback).expect (fun tab => f (tab j)) = (d j).expect f := by
  induction js with
  | nil => simp at hj
  | cons i rest ih =>
    by_cases h : j = i
    · subst i
      simp only [tableDraw, Draw.expect_bind, Draw.expect, ↓reduceIte, Draw.expect_const]
    · have hr := (List.mem_cons.mp hj).resolve_left h
      simp only [tableDraw, Draw.expect_bind, Draw.expect, ite_eq_right h, Draw.expect_const, ih hr]

end PortUC
