import MpcUC.Upstream.Real

/-!
GEO Algorithm 5. Separate the exact real reference from a reference
rounded to the nearest millionth. For the retained branch propagate
lookup and public coefficient errors through the actual floor rescaling.
All error budgets here are measured in output units of size 2⁻ᶠ.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Analytic

/-- Nearest millionth, with ties towards positive infinity. -/
def microUnits (x : ℝ) : Int := ⌊x * 1000000 + 1 / 2⌋

theorem exp_neg_eight_micro : microUnits (Real.exp (-8)) = 335 := by
  rw [microUnits, Int.floor_eq_iff]
  obtain ⟨lo, hi⟩ := exp_neg_eight
  constructor <;> norm_num <;> linarith

/-- At the endpoint the strict cutoff outputs zero. This uses a reference
rounded to the 10⁻⁶ grid, distinct from the real reference in cutoff_endpoint. -/
theorem endpoint_micro_ulp :
    ulp 12 ((microUnits (Real.exp (-8)) : ℝ) / 1000000) 0 = 1.37216 := by
  rw [exp_neg_eight_micro]
  norm_num [ulp]

variable {l f : Nat}

theorem ulp_triangle (f : Nat) (x y z : ℝ) :
    ulp f x z ≤ ulp f x y + ulp f y z := by
  unfold ulp
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_le x y z) (by positivity)

/-- Applies also to negative encoded lookup values. The floor contributes
strictly less than one unit, with no assumption about how the table was made. -/
theorem floor_rescale_ulp (a : RangeExp.Params l f) (s : BitVec l) :
    ulp f (argument f s.toInt * argument f a.coeff)
      (argument f (RangeExp.rescale a s)) < 1 := by
  have hs : 0 < (2 : ℝ)^f := by positivity
  obtain ⟨lo, hi⟩ := RangeExp.floor_bounds a s
  unfold RangeExp.scale at lo hi
  have lower : (RangeExp.rescale a s : ℝ) ≤ s.toInt * (a.coeff : ℝ) / 2^f :=
    (le_div_iff₀ hs).mpr (by exact_mod_cast lo)
  have upper : s.toInt * (a.coeff : ℝ) / 2^f < (RangeExp.rescale a s : ℝ) + 1 :=
    (div_lt_iff₀ hs).mpr (by exact_mod_cast hi)
  have scaleAbs (u v : ℝ) : |u-v| * 2^f = |u * 2^f - v * 2^f| := by
    rw [← sub_mul, abs_mul, abs_of_pos hs]
  rw [ulp, argument_eq, argument_eq, argument_eq, scaleAbs, mul_assoc,
    div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne', div_mul_eq_mul_div,
    abs_of_nonneg (sub_nonneg.mpr lower)]
  linarith

/-- The two factors are perturbed one at a time. The first weight uses
the actual encoded coefficient, so the cross term is already included. -/
theorem product_ulp (f : Nat) (x y u v : ℝ) :
    ulp f (x * y) (u * v) ≤ |v| * ulp f x u + |x| * ulp f y v := by
  refine (ulp_triangle f (x * y) (x * v) (u * v)).trans ?_
  unfold ulp
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact le_of_eq (by ring)

/-- Conditional end-to-end error for the corrected retained branch. The
two constant units account for range reduction and floor rescaling. -/
theorem retained_total_ulp (a : RangeExp.Params l f) (q : RangeExp.Request l f)
    (o : RangeExp.Pair l) (ok : RangeExp.post a q o)
    (h : RangeExp.value q < 8 * RangeExp.scale f)
    {lookupErr coeffErr : ℝ}
    (he : ulp f (Real.exp (reducedInput q))
      (argument f (a.lookup (RangeExp.reduced q)).toInt) ≤ lookupErr)
    (hc : ulp f (Real.exp (-4)) (argument f a.coeff) ≤ coeffErr) :
    ulp f (Real.exp (-input q)) (argument f (o.1 + o.2).toInt) <
      2 + |argument f a.coeff| * lookupErr + Real.exp (reducedInput q) * coeffErr := by
  rw [RangeExp.post, RangeExp.expected, ite_eq_left h] at ok
  rw [ok]
  let s := a.lookup (RangeExp.reduced q)
  let x := Real.exp (reducedInput q)
  let c := argument f a.coeff
  have prod := product_ulp f x (Real.exp (-4)) (argument f s.toInt) c
  rw [abs_of_pos (show 0 < x from Real.exp_pos _)] at prod
  have total := prod.trans (add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg c))
    (mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)))
  refine (ulp_triangle f _ (x * Real.exp (-4)) _).trans_lt ?_
  refine (add_le_add_right (ulp_triangle f _ (argument f s.toInt * c) _) _).trans_lt ?_
  linarith only [retained_shift_ulp q h, total, floor_rescale_ulp a s]

/-- A single bound for every output tape of the certified service at
precision 12. Only a retained input needs the lookup accuracy hypothesis. -/
theorem range_tapes_ulp (a : RangeExp.Params l 12) (p : Bool)
    (q : RangeExp.Request l 12) {lookupErr coeffErr : ℝ}
    (he : RangeExp.value q < 8 * RangeExp.scale 12 →
      ulp 12 (Real.exp (reducedInput q))
        (argument 12 (a.lookup (RangeExp.reduced q)).toInt) ≤ lookupErr)
    (hc : ulp 12 (Real.exp (-4)) (argument 12 a.coeff) ≤ coeffErr) :
    (RangeExp.service a p q).All (fun z =>
      ulp 12 (Real.exp (-input q)) (argument 12 (z.1.1 + z.1.2).toInt) <
        if RangeExp.value q < 8 * RangeExp.scale 12 then
          2 + |argument 12 a.coeff| * lookupErr + Real.exp (reducedInput q) * coeffErr
        else 1.375) := by
  have ok := RangeExp.correct a p q
  generalize RangeExp.service a p q = d at ok ⊢
  induction d with
  | coin _ _ ih₁ ih₂ => exact ⟨ih₁ ok.1, ih₂ ok.2⟩
  | pure z =>
    simp only [PortUC.Draw.All]
    split
    · rename_i h
      exact retained_total_ulp a q z.1 ok h (he h) hc
    · rename_i h
      exact discarded_ulp a q z.1 ok (le_of_not_gt h)

end Study.GEO.Analytic
