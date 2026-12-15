import MpcUC.Upstream.GeoGMW
import MpcUC.Upstream.Error

/-! Numerical obligations of the masked GMW functionality, independent of
both parties' mask contributions. The ULP reference here is the exact real. -/
set_option autoImplicit false
namespace Study.GEO.Circuit
open Study.Upstream.GMW Analytic
variable {l f : Nat}

theorem alg5_post (a : RangeExp.Params l f) (q : RangeExp.Request l f) (r s : BitVec l) :
    RangeExp.post a q (unpack (masked (impl5 a) (submit q.x r s))) := by
  have h : f+4 ≤ l ∧ 0 ≤ (q.x.1 + q.x.2).toInt := ⟨q.width, q.hx⟩
  simp only [RangeExp.post, Study.Upstream.GMW.reconstruct, (alg5 a).correct, ref5, dite_eq_left h]
  exact RangeExp.target_exact a q

theorem alg5_ulp (a : RangeExp.Params l 12) (q : RangeExp.Request l 12) (r s : BitVec l)
    {lookupErr coeffErr : ℝ}
    (he : RangeExp.value q < 8 * RangeExp.scale 12 →
      ulp 12 (Real.exp (reducedInput q)) (argument 12 (a.lookup (RangeExp.reduced q)).toInt)
        ≤ lookupErr)
    (hc : ulp 12 (Real.exp (-4)) (argument 12 a.coeff) ≤ coeffErr) :
    let o := unpack (masked (impl5 a) (submit q.x r s))
    ulp 12 (Real.exp (-input q)) (argument 12 (o.1 + o.2).toInt) <
      if RangeExp.value q < 8 * RangeExp.scale 12 then
        2 + |argument 12 a.coeff| * lookupErr + Real.exp (reducedInput q) * coeffErr
      else 1.375 := by
  have ok := alg5_post a q r s
  dsimp only
  split
  · rename_i h
    exact retained_total_ulp a q _ ok h (he h) hc
  · rename_i h
    exact discarded_ulp a q _ ok (le_of_not_gt h)

end Study.GEO.Circuit
