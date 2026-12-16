import MpcUC.CrypTen.Layer
import MpcUC.CrypTen.SignedWrap

/-!
# Accuracy of the composed private dot product, local division and ReLU

For the signed two-party rounding convention, derive a tail bound from
the actual real protocol, by its output law and the probability that
the two intermediate signed shares wrap. The threshold is two output
units. It is not a distinguishing advantage or a bound on input encoding.
-/
set_option autoImplicit false
namespace CrypTen.Layer.Scaled
open PortUC PortUC.Bridge PortUC.Bridge.Staged Bilinear

variable {n : Nat} (d : Rescale.Divisor 64)

def rounded (x m : Word) := max 0 (Rescale.decode (Rescale.applyShares d (m, x - m)))

/-- Equality of test expectations on every fixed input. The randomness left
after reconstruction is precisely the first raw product share. -/
theorem distribution (p : Bool) (q : Request n) (f : Int → Rat) :
    (real d n p q).expect (fun z => f (join z.1).toInt) =
      (uniform 64).expect (fun m => f (rounded d ((dot 64 n).target q) m)) := by
  rw [((certified d n).refines p).sameOutput q (fun o => f (join o).toInt)]
  let x := (dot 64 n).target q
  change (((uniform 64).bind (fun m => Draw.pure (m,x-m))).bind (fun b =>
    ((uniform 64).bind (fun r => Draw.pure
      (r, Logic.relu (join (Rescale.applyShares d b)) - r))).bind (fun o =>
        Draw.pure (o, (Contract.own p q, Contract.own p b), Contract.own p o)))).expect _ = _
  have clear (v r : Word) : join (r,v-r) = v := by simp [join]
  simp only [Draw.expect_bind, Draw.expect, clear, Logic.relu_signed, Draw.expect_const]
  rfl

private theorem mono {α : Type} (c : Draw α) (f g : α → Rat)
    (le : ∀ i, f i ≤ g i) : c.expect f ≤ c.expect g := by
  induction c with
  | pure i => exact le i
  | coin _ _ l r =>
    simp only [Draw.expect]
    exact div_le_div_of_nonneg_right (add_le_add l r) (by decide)

noncomputable def failure (q : Request n) (y : Int) : Rat :=
  if |max 0 ((exactDot q : ℝ) / d.val.toInt) - y| < (2 : ℝ) then 0 else 1

theorem safe_round (x m : Word) (safe : x.toInt = m.toInt + (x-m).toInt) :
    |max 0 ((x.toInt : ℝ) / d.val.toInt) - rounded d x m| < (2 : ℝ) := by
  have eq : Rescale.decode (m,x-m) = x.toInt := by simp [Rescale.decode]
  have bound := Rescale.error_lt_two d (m,x-m) (eq.trans safe)
  rw [eq] at bound
  rw [rounded, Int.cast_max, Int.cast_zero, max_comm (0 : ℝ), max_comm (0 : ℝ)]
  exact lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) bound

/-- Fixed-point tail bound under an integer range condition on the dot
product. No hypothesis on the actual random shares is required here. -/
theorem error_probability (p : Bool) (q : Request n) (h : Fits q) :
    (real d n p q).expect (fun z => failure d q (join z.1).toInt) ≤
      ((exactDot q + 1).natAbs : Rat) / 2^64 := by
  rw [distribution d p q (failure d q)]
  refine le_trans ?_ (le_of_eq ((SignedWrap.probability ((dot 64 n).target q)).trans ?_))
  · apply mono
    intro m
    unfold SignedWrap.bad
    split
    · rename_i safe
      have good := safe_round d _ _ safe
      rw [dot_signed q h] at good
      unfold failure
      rw [ite_eq_left good]
    · unfold failure
      split <;> decide
  · rw [dot_signed q h]

end CrypTen.Layer.Scaled
