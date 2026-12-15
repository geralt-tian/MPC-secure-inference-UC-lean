import MpcUC.Upstream.ExpFactors
import MpcUC.Upstream.SinFactors
import MpcUC.Upstream.GeoAccuracy
import MpcUC.Upstream.Rounding

/-!
From individual factor errors to the reconstructed word. Exact flooring
adds less than one output ULP. With the local shifts the carry can cost
one additional ULP. No statistical independence of the carry is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Circuit
open Study.Upstream.GMW Analytic
variable {n k μ f d l : Nat}

/-- Reconstruct the two outputs of the masked circuit on honest inputs. -/
def decodeWord (F : WordFn n k) (q : BitVec n × BitVec n) (r s : BitVec k) :=
  let z := unpack (masked F (submit q r s))
  z.1 + z.2

theorem decodeWord_eq (F : WordFn n k) (q : BitVec n × BitVec n) (r s : BitVec k) :
    decodeWord F q r s = F q := Study.Upstream.GMW.reconstruct F q r s

section Power
variable (a : Tables.Exp.Params μ f d l) (q : BitVec (f+3) × BitVec (f+3))
    (base : ℝ) (hb : 0 < base)
    (fit : Room l (52-d) (Tables.Exp.entry a q (Tables.slot q)))
include hb fit

theorem alg4_ulp (r s : BitVec l) :
    ulp d (base ^ argument f (q.1+q.2).toInt)
      (argument d (decodeWord (Tables.Exp.output a) q r s).toInt) <
      ExpFactors.budget a q base + 1 := by
  rw [decodeWord_eq, (alg4 a).correct, signed_pair]
  exact exact_row a.shiftFits _ fit (ExpFactors.selected_ulp a q base hb)

theorem alg4_shift_ulp (m : Fin 3 → Tables.Exp.Full μ) (r s : BitVec l) :
    ulp d (base ^ argument f (q.1+q.2).toInt)
      (argument d (decodeWord (impl4Shift a m) q r s).toInt) <
      ExpFactors.budget a q base + 2 := by
  rw [decodeWord_eq, (alg4_shift a m).correct, signed_pair]
  exact shift_row a.shiftFits _ (m (Tables.slot q)) fit (ExpFactors.selected_ulp a q base hb)

end Power

section Sine
variable (a : Tables.Sin.Params n d l) (q : BitVec (n+1) × BitVec (n+1))
    (f : Nat) (safe : SinFactors.NoWrap a q)
    (fit : Room (5+d) (58-d) (Tables.Sin.entry a q (Tables.slot q)))
include safe fit

theorem alg6_ulp (r s : BitVec l) :
    ulp d (Real.sin (argument f (q.1+q.2).toInt))
      (argument d (decodeWord (Tables.Sin.output a) q r s).toInt) <
      SinFactors.budget a q f + 1 := by
  rw [decodeWord_eq, signed_pair, Tables.Sin.output, BitVec.toInt_signExtend_of_le a.outputFits,
    Tables.Sin.lookupWord, Tables.selected]
  exact exact_row a.shiftFits _ fit (SinFactors.entry_ulp a q f safe)

theorem alg6_shift_ulp (m : Fin 3 → BitVec 64) (r s : BitVec l) :
    ulp d (Real.sin (argument f (q.1+q.2).toInt))
      (argument d (decodeWord (impl6Shift a m) q r s).toInt) <
      SinFactors.budget a q f + 2 := by
  rw [decodeWord_eq, signed_pair, impl6Shift, Tables.Sin.algorithm6]
  exact shift_row a.shiftFits _ (m (Tables.slot q)) fit (SinFactors.entry_ulp a q f safe)

end Sine

/-- Plug the exact-floor exponential of Algorithm 4 into Algorithm 5.
All errors in the retained branch now refer to individual encoded factors
and to the public coefficient. A discarded input needs no row-fit proof. -/
theorem alg5_table_ulp (a : Tables.Exp.Params μ 12 12 l)
    (c : Int) (hc : 0 ≤ c ∧ c ≤ (2 : Int)^12) (q : RangeExp.Request l 12)
    (fit : RangeExp.value q < 8 * RangeExp.scale 12 →
      Room l (52-12) (Tables.Exp.entry a (RangeExp.reduced q) (Tables.slot (RangeExp.reduced q))))
    (r s : BitVec l) :
    let u := RangeExp.reduced q
    let E := expFactorError a u (Tables.slot u) 12
      (Real.exp (argument 12 u.1.toNat)) (Real.exp (argument 12 u.2.toNat))
      (Real.exp (argument 12 (Identities.offset (2^(12+2)) (Tables.coefficient u))))
    let z := decodeWord (impl5 (Tables.Exp.rangeParams a c hc)) q.x r s
    ulp 12 (Real.exp (-input q)) (argument 12 z.toInt) <
      if RangeExp.value q < 8 * RangeExp.scale 12 then
        2 + |argument 12 c| * (E+1) + Real.exp (reducedInput q) *
          ulp 12 (Real.exp (-4)) (argument 12 c)
      else 1.375 := by
  dsimp only
  apply alg5_ulp (Tables.Exp.rangeParams a c hc) q r s _ le_rfl
  intro h
  exact (exact_row a.shiftFits _ (fit h) (exp_selected_ulp a (RangeExp.reduced q) 12)).le

end Study.GEO.Circuit
