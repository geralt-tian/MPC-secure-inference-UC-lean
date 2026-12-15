import MpcUC.Upstream.Returns
import MpcUC.Upstream.ShiftLeak
import MpcUC.Upstream.TableAccuracy

/-!
# GEO results at the private poll interface

Exact truncation and local shifts have different ideal disclosures. The
latter additionally release local low words. Error bounds hold for every
supported pair of replies and do not average over the discarded carry.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Staged
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open PortUC.Shared (Pair)
open Analytic Cslib.Crypto.Protocols.UC
variable {w k n μ f d l κ : Nat} {p : Bool}

theorem run1 {q : Request} {o : Outputs}
    (h : Returns Request.inputs Algorithm1.service κ p q o) :
    ((o.1 + o.2).toNat : Int) = mw q.H q.a q.b :=
  h.post Algorithm1.accepted

theorem run2 {q : Lift.Wide} {o : Outputs}
    (h : Returns Lift.Wide.inputs Lift.service κ p q o) :
    ((o.1 + o.2).toNat : Int) = Lift.target q :=
  h.post Lift.accepted

theorem run3 {q : Division.Request w k} {o : Division.Outputs w}
    (h : Returns (Division.Request.inputs w k) (Division.service w k) κ p q o) :
    (o.1 + o.2).toInt = signed q.H q.a q.b / q.d :=
  h.post (Division.accepted w k)

/-- A local-shift service with the observed party's discarded low bits
available at start. Each word has width 52-d in this instance. -/
theorem alg4_shift (a : Tables.Exp.Params μ f d l) :
    Realizes (server pair (ShiftLeak.service (ShiftLeak.expPlan a))).protocol
      (server pair (ShiftLeak.spec (ShiftLeak.expPlan a)).ideal).functionality :=
  realizes pair (ShiftLeak.alg4_accepted a)

/-- The analogous local-shift service for sine uses three 58-d bit words. -/
theorem alg6_shift (a : Tables.Sin.Params n d l) :
    Realizes (server pair (ShiftLeak.service (ShiftLeak.sinPlan a))).protocol
      (server pair (ShiftLeak.spec (ShiftLeak.sinPlan a)).ideal).functionality :=
  realizes pair (ShiftLeak.alg6_accepted a)

private theorem with_carry {v E : ℝ} {b k : Nat} (hd : d ≤ k) (x : BitVec w)
    (fit : Room b (k-d) x) (he : ulp d v (argument k x.toInt) ≤ E)
    (c : Int) (hc : c = 0 ∨ c = 1) :
    ulp d v (argument d (BitVec.ofInt b (Shift.floorValue (k-d) x - c)).toInt) <
      E + 2 := by
  refine (row_bound hd x fit he _ hc).trans_le ?_
  rcases hc with rfl|rfl <;> push_cast <;> linarith

section Power
variable (a : Tables.Exp.Params μ f d l) (q : Pair (f+3)) (base : ℝ)
    (hb : 0 < base) (fit : Room l (52-d) (Tables.Exp.entry a q (Tables.slot q)))
    {o : Pair l}
include hb fit

theorem alg4_ulp (h : Returns (Inputs.pair _) (Shared.real (Tables.Exp.program a)) κ p q o) :
    ulp d (base ^ argument f (q.1 + q.2).toInt) (argument d (o.1 + o.2).toInt) <
      ExpFactors.budget a q base + 1 := by
  have e : o.1 + o.2 = Tables.Exp.target a q := h.post (Tables.Exp.accepted a)
  rw [e, signed_pair]
  exact exact_row a.shiftFits _ fit (ExpFactors.selected_ulp a q base hb)

theorem alg4_shift_ulp
    (h : Returns (Inputs.pair _) (ShiftLeak.service (ShiftLeak.expPlan a)) κ p q o) :
    ulp d (base ^ argument f (q.1 + q.2).toInt) (argument d (o.1 + o.2).toInt) <
      ExpFactors.budget a q base + 2 := by
  obtain ⟨c,hc,eq⟩ := h.post (ShiftLeak.alg4_accepted a)
  rw [eq, signed_pair]
  exact with_carry a.shiftFits _ fit (ExpFactors.selected_ulp a q base hb) c hc

end Power

section Sine
variable (a : Tables.Sin.Params n d l) (q : Pair (n+1)) (f : Nat)
    (safe : SinFactors.NoWrap a q) (fit : Room (5+d) (58-d) (Tables.Sin.entry a q (Tables.slot q)))
    {o : Pair l}
include safe fit

theorem alg6_ulp (h : Returns (Inputs.pair _) (Shared.real (Tables.Sin.program a)) κ p q o) :
    ulp d (Real.sin (argument f (q.1+q.2).toInt)) (argument d (o.1 + o.2).toInt) <
      SinFactors.budget a q f + 1 := by
  have e : o.1 + o.2 = Tables.Sin.target a q := h.post (Tables.Sin.accepted a)
  rw [e, signed_pair, ← Tables.Sin.exact, Tables.Sin.output, BitVec.toInt_signExtend_of_le a.outputFits,
    Tables.Sin.lookupWord, Tables.selected]
  exact exact_row a.shiftFits _ fit (SinFactors.entry_ulp a q f safe)

theorem alg6_shift_ulp
    (h : Returns (Inputs.pair _) (ShiftLeak.service (ShiftLeak.sinPlan a)) κ p q o) :
    ulp d (Real.sin (argument f (q.1+q.2).toInt)) (argument d (o.1 + o.2).toInt) <
      SinFactors.budget a q f + 2 := by
  obtain ⟨c,hc,eq⟩ := h.post (ShiftLeak.alg6_accepted a)
  rw [eq, signed_pair]
  change ulp _ _ (argument d (BitVec.signExtend l (BitVec.ofInt (5+d)
    (Shift.floorValue (58-d) (Tables.Sin.entry a q (Tables.slot q)) - c))).toInt) < _
  rw [BitVec.toInt_signExtend_of_le a.outputFits]
  exact with_carry a.shiftFits _ fit (SinFactors.entry_ulp a q f safe) c hc

end Sine

theorem alg5_ulp (a : RangeExp.Params l 12) (q : RangeExp.Request l 12)
    {lookupErr coeffErr : ℝ}
    (he : RangeExp.value q < 8 * RangeExp.scale 12 →
      ulp 12 (Real.exp (reducedInput q)) (argument 12 (a.lookup (RangeExp.reduced q)).toInt)
        ≤ lookupErr)
    (hc : ulp 12 (Real.exp (-4)) (argument 12 a.coeff) ≤ coeffErr)
    {o : Pair l} (h : Returns (RangeExp.Request.inputs l 12) (RangeExp.service a) κ p q o) :
    ulp 12 (Real.exp (-input q)) (argument 12 (o.1 + o.2).toInt) <
      if RangeExp.value q < 8 * RangeExp.scale 12 then
        2 + |argument 12 a.coeff| * lookupErr + Real.exp (reducedInput q) * coeffErr
      else 1.375 := by
  have ok : RangeExp.post a q o := h.post (RangeExp.accepted a)
  split
  · rename_i hlt
    exact retained_total_ulp a q _ ok hlt (he hlt) hc
  · rename_i hlt
    exact discarded_ulp a q _ ok (le_of_not_gt hlt)

end Study.GEO.Staged
