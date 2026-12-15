import MpcUC.Upstream.ShiftPrivacy

/-!
# GEO local shifts with explicit leakage of the discarded bits

The ideal service releases the submitted local share and the low bits of
all three local pre-shift rows at activation. It releases the local output
share at completion. The carry depends only on these low bits and on the
selected *secret* entry, which the simulator does not receive.

The observed party's row shares are sampled first. The opposite shares are
their additive complements. The PMF comparison below verifies this convention
also for the second party. This is an ideal-gate hybrid with fresh independent
masks, not an output-only simulation.
-/
set_option autoImplicit false
namespace Study.GEO.ShiftLeak
open PortUC
open PortUC.Shared (Pair atSide)
open Cslib.Probability.PMF
open Shift

variable {w k l n μ f d : Nat} {A : Type}

abbrev Rows (w : Nat) := Fin 3 → BitVec w

private def triple (w : Nat) : (BitVec w × BitVec w × BitVec w) ≃ Rows w where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun m := (m 0, m 1, m 2)
  left_inv _ := rfl
  right_inv m := by funext i; fin_cases i <;> rfl

def sample (w : Nat) : Draw (Rows w) :=
  (uniform w).bind fun x => (uniform w).bind fun y => (uniform w).bind fun z =>
    .pure (triple w (x,y,z))

theorem sample_pmf (w : Nat) : (sample w).pmf = uniformOfFintype (Rows w) := by
  simp only [sample, Draw.pmf_bind, Draw.pmf, uniform_pmf_eq]
  change ((uniformOfFintype (BitVec w)).bind fun x =>
    (uniformOfFintype (BitVec w)).bind fun y =>
      (uniformOfFintype (BitVec w)).map fun z => triple w (x,y,z)) = _
  simp only [uniformOfFintype_bind_map]
  exact uniformOfFintype_map_equiv (triple w)

/-- A uniform row tape factors as independent low and high tapes. -/
def join (hk : k ≤ w) : (Rows k × Rows (w-k)) ≃ Rows w where
  toFun t i := (t.2 i ++ t.1 i).cast (Nat.sub_add_cancel hk)
  invFun m := (fun i => (m i).extractLsb' 0 k, fun i => (m i).extractLsb' k (w-k))
  left_inv t := by
    apply Prod.ext <;> funext i <;>
      simp only [BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_left,
        BitVec.extractLsb'_append_eq_right]
  right_inv m := by
    funext i
    dsimp only
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
    rw [BitVec.extractLsb'_eq_cast (by omega)]
    simp

theorem join_low (hk : k ≤ w) (lo : Rows k) (hi : Rows (w-k)) (i : Fin 3) :
    (join hk (lo,hi) i).setWidth k = lo i := by
  change ((hi i ++ lo i).cast (Nat.sub_add_cancel hk)).setWidth k = _
  rw [BitVec.setWidth_cast, BitVec.setWidth_append_eq_right]

private theorem residue (hk : k ≤ w) (x : BitVec w) :
    x.toInt % divisor k = ((x.setWidth k).toNat : Int) := by
  have h := FixedPoint.low hk x.toInt
  rw [BitVec.ofInt_toInt] at h
  have hp : 0 < divisor k := by unfold divisor; positivity
  rw [h, BitVec.toNat_ofInt]
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')).symm

private theorem carry_low (hk : k ≤ w) (x m r : BitVec w)
    (h : m.setWidth k = r.setWidth k) :
    carry k m (x-m) = carry k r (x-r) := by
  have e : carry k m (x-m) = 1 ↔ carry k r (x-r) = 1 := by
    rw [carry_iff hk, carry_iff hk, BitVec.add_comm m, BitVec.add_comm r,
      BitVec.sub_add_cancel, BitVec.sub_add_cancel, residue hk m, residue hk r, h]
  unfold carry at *
  split <;> split <;> omega

def other (x m : Rows w) : Rows w := fun i => x i - m i

private theorem invol (x m : Rows w) : other x (other x m) = m := by
  funext i
  change x i - (x i - m i) = m i
  calc
    _ = (m i + (x i - m i)) - (x i - m i) := by
      rw [BitVec.add_comm (m i), BitVec.sub_add_cancel]
    _ = _ := BitVec.add_sub_cancel _ _

/-- `extra` samples independently shared auxiliary replies. The final
encoding may narrow or sign-extend the result after the local shifts. -/
structure Plan (n w k l : Nat) (A : Type) where
  fits : k ≤ w
  rows : Pair n → Rows w
  index : Pair n → Fin 3
  encode : Int → BitVec l
  result : Pair n → Rows w → BitVec l
  extra : Draw A
  evaluates : ∀ q m, result q m =
    let j := index q
    let x := rows q j
    encode (floorValue k x - carry k (m j) (x - m j))

variable (a : Plan n w k l A)

/-- The result is symmetric in the two masks even when there is a carry. -/
theorem symmetric (q : Pair n) (m : Rows w) :
    a.result q (other (a.rows q) m) = a.result q m := by
  have he := congrFun (invol (a.rows q) m) (a.index q)
  simp only [a.evaluates, other] at he ⊢
  rw [he]
  unfold carry
  rw [Int.add_comm ((_ - _ : BitVec w).toInt % divisor k)]

theorem low_only (q : Pair n) (lo : Rows k) (hi : Rows (w-k)) :
    a.result q (join a.fits (lo, hi)) = a.result q (join a.fits (lo, fun _ => 0)) := by
  simp only [a.evaluates]
  rw [carry_low a.fits _ (join a.fits (lo,hi) (a.index q))
    (join a.fits (lo,fun _ => 0) (a.index q)) (by rw [join_low, join_low])]

abbrev Early (n w : Nat) (A : Type) := BitVec n × Rows w × A
abbrev Leak (n k : Nat) := BitVec n × Rows k

def share (r value : BitVec l) : Pair l := (r, value-r)

/-- The observed party sees every full pre-shift row and all sampled
auxiliary replies. Its final fresh share is delivered only at completion. -/
def service (p : Bool) : Port (Pair n) (Pair l) (Early n w A) (BitVec l) :=
  fun q => (uniform l).bind fun r => (sample k).bind fun lo =>
    (sample (w-k)).bind fun hi => a.extra.bind fun u =>
      let m := join a.fits (lo,hi)
      let o := share r (a.result q m)
      .pure (o, (atSide p q.1 q.2, m, u), atSide p o.1 o.2)

/-- The ideal service needs only low words to account for the carry. -/
def combined (p : Bool) : Port (Pair n) (Pair l) (Leak n k × BitVec l) Unit :=
  fun q => (uniform l).bind fun r => (sample k).bind fun lo =>
    let o := share r (a.result q (join a.fits (lo,fun _ => 0)))
    .pure (o, ((atSide p q.1 q.2, lo), atSide p o.1 o.2), ())

def post (q : Pair n) (o : Pair l) : Prop :=
  ∃ c : Int, (c = 0 ∨ c = 1) ∧
    o.1 + o.2 = a.encode (floorValue k (a.rows q (a.index q)) - c)

private theorem all {B : Type} (d : Draw B) {P : B → Prop} (h : ∀ x, P x) :
    d.All P := by
  induction d with
  | pure x => exact h x
  | coin _ _ e f => exact ⟨e, f⟩

def spec : Spec (Pair n) (Pair l) (Leak n k) (BitVec l) where
  ideal p := delay (combined a p) id
  post := post a
  sound := by
    intro p q
    simp only [delay, combined, Draw.all_bind, Draw.All]
    apply all
    intro r
    apply all
    intro lo
    simp only [post, share, BitVec.add_comm r, BitVec.sub_add_cancel, a.evaluates]
    refine ⟨_, ?_, rfl⟩
    unfold carry
    split <;> simp
  stable := by
    intro p p' q f
    simp only [delay, combined, Draw.expect_bind, Draw.expect]

def simulate (z : Leak n k × BitVec l) : Draw (Early n w A × BitVec l) :=
  (sample (w-k)).bind fun hi => a.extra.bind fun u =>
    .pure ((z.1.1, join a.fits (z.1.2,hi), u), z.2)

def start (z : Leak n k) : Draw (Early n w A × (BitVec l → BitVec l)) :=
  (sample (w-k)).bind fun hi => a.extra.bind fun u =>
    .pure ((z.1, join a.fits (z.2,hi), u), id)

theorem causal : SplitLaw (simulate a) id (start a) := by
  intro z f
  simp only [simulate, start, Draw.expect_bind, Draw.expect, id]

theorem localLaw (p : Bool) : LocalLaw (service a p) (combined a p) (simulate a) := by
  intro q f
  simp only [service, combined, simulate, Draw.expect_bind, Draw.expect]
  apply Draw.congr
  intro r
  apply Draw.congr
  intro lo
  apply Draw.congr
  intro hi
  rw [low_only a q lo hi]

theorem accepted : Certified (spec a) (service a) :=
  ⟨fun p => (localLaw a p).delay (causal a)⟩

/-- The auxiliary tape includes the high bits of the party's wide LUT reply.
The remaining low bits are exactly its local output at completion. -/
def expPlan (b : Tables.Exp.Params μ f d l) :
    Plan (f+3) (2*(μ+10)+34) (52-d) l
      ((BitVec (2*(μ+10)) × BitVec 2) × BitVec (2*μ+2+d-l)) where
  fits := by omega
  rows := Tables.Exp.entry b
  index := Tables.slot
  encode := BitVec.ofInt l
  result := ShiftPrivacy.expResult b
  extra := (uniform (2*μ+2+d-l)).bind fun hi =>
    (Pads.draw (R := BitVec (2*(μ+10)) × BitVec 2)).bind fun t => .pure (t, hi)
  evaluates := Tables.Exp.algorithm4 b

/-- In Algorithm 6 retain a fresh share of one term in each row as well
as their local sum. Together these determine both local term shares. -/
def sinPlan (b : Tables.Sin.Params n d l) :
    Plan (n+1) 64 (58-d) l
      (Tables.Sin.Products × Rows 64 × BitVec 2 × BitVec (5+d)) where
  fits := by omega
  rows := Tables.Sin.entry b
  index := Tables.slot
  encode x := (BitVec.ofInt (5+d) x).signExtend l
  result := ShiftPrivacy.sinResult b
  extra := (sample 64).bind fun u =>
    (Pads.draw (R := Tables.Sin.Products × BitVec 2 × BitVec (5+d))).bind fun v =>
      .pure (v.1, u, v.2)
  evaluates := by
    intro q m
    unfold ShiftPrivacy.sinResult
    rw [Tables.shifted_exact _ _ _ (by have := b.shiftFits; omega)]

theorem alg4_accepted (b : Tables.Exp.Params μ f d l) :
    Certified (spec (expPlan b)) (service (expPlan b)) := accepted _

theorem alg6_accepted (b : Tables.Sin.Params n d l) :
    Certified (spec (sinPlan b)) (service (sinPlan b)) := accepted _

/-- The projected tape and caller outputs have the previously studied joint
law. Auxiliary local masks are independent of this pair. -/
theorem service_pmf (p : Bool) (q : Pair n) :
    (service a p q).pmf = (ShiftPrivacy.joint (a.result q)).bind fun z =>
      a.extra.pmf.map fun u =>
        (z.1, (atSide p q.1 q.2, z.2, u), atSide p z.1.1 z.1.2) := by
  simp only [service, Draw.pmf_bind, Draw.pmf, uniform_pmf_eq, sample_pmf,
    ShiftPrivacy.joint, PMF.bind_bind, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext r
  exact uniformOfFintype_bind_bind_equiv (join a.fits) (fun m =>
    a.extra.pmf.map fun u =>
      (share r (a.result q m), (atSide p q.1 q.2, m, u), atSide p r (a.result q m-r)))

theorem joint_pmf (p : Bool) (q : Pair n) :
    (service a p q).pmf.map (fun z => (z.1,z.2.1.2.1)) =
      ShiftPrivacy.joint (a.result q) := by
  rw [service_pmf]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have aux (z : Pair l × Rows w) :
      a.extra.pmf.map (fun _ => (z.1, z.2)) = PMF.pure z :=
    PMF.map_const _ _
  simp only [aux, PMF.bind_pure]

/-- Reorient a row tape sampled for party zero toward the observed party.
No reordering of caller outputs or change of the selected slot is needed. -/
def observe (p : Bool) (q : Pair n) (z : Pair l × Rows w) : Pair l × Rows w :=
  (z.1, atSide p z.2 (other (a.rows q) z.2))

theorem reorient (p : Bool) (q : Pair n) :
    (ShiftPrivacy.joint (a.result q)).map (observe a p q) =
      ShiftPrivacy.joint (a.result q) := by
  cases p with
  | false => exact PMF.map_id _
  | true =>
    let e : Rows w ≃ Rows w :=
      ⟨other (a.rows q), other (a.rows q), invol _, invol _⟩
    simp only [ShiftPrivacy.joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    apply congrArg (PMF.bind _)
    funext r
    conv_rhs => rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
    simp only [Function.comp_def, observe, atSide, e, Equiv.coe_fn_mk, symmetric, ↓reduceIte]

theorem alg4_joint (b : Tables.Exp.Params μ f d l) (p : Bool) (q : Pair (f+3)) :
    (service (expPlan b) p q).pmf.map (fun z => (z.1, z.2.1.2.1)) =
      ((uniformOfFintype (Fin 3 → Tables.Exp.Full μ)).bind fun m =>
        let v := Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry b q) m q
        (uniformOfFintype (BitVec (2*μ+2+d))).map fun r =>
          ((r.setWidth l, (v-r).setWidth l), m)).map (observe (expPlan b) p q) := by
  rw [joint_pmf, ShiftPrivacy.alg4_joint]
  exact (reorient (expPlan b) p q).symm

theorem alg6_joint (b : Tables.Sin.Params n d l) (p : Bool) (q : Pair (n+1)) :
    (service (sinPlan b) p q).pmf.map (fun z => (z.1, z.2.1.2.1)) =
      ((uniformOfFintype (Rows 64)).bind fun u =>
        (uniformOfFintype (Rows 64)).bind fun v =>
          let m := fun i => v i + u i
          (uniformOfFintype (BitVec l)).map fun r =>
            ((r, ShiftPrivacy.sinResult b q m - r), m)).map (observe (sinPlan b) p q) := by
  rw [joint_pmf, ShiftPrivacy.alg6_joint]
  exact (reorient (sinPlan b) p q).symm

/-- Keeping only the low words from the real view yields exactly the ideal
joint distribution, including both caller shares and the local late share. -/
theorem leakage_pmf (p : Bool) (q : Pair n) :
    (service a p q).pmf.map (fun z =>
      (z.1, (z.2.1.1, fun i => (z.2.1.2.1 i).setWidth k), z.2.2)) =
      ((spec a).ideal p q).pmf := by
  rw [← Draw.pmf_map]
  apply Draw.pmf_eq_of_expect
  intro F
  rw [Draw.expect_bind, localLaw a p]
  simp only [simulate, spec, delay, id, Draw.expect_bind, Draw.expect,
    join_low, Draw.expect_const]

private theorem terms_fixed (b : Tables.Sin.Params n d l) (q : Pair (n+1)) (u : Rows 64) :
    ((uniformOfFintype (Rows 64)).bind fun v =>
      let m := fun i => v i + u i
      (uniformOfFintype (BitVec l)).map fun r =>
        ((r, ShiftPrivacy.sinResult b q m - r), m)) =
      ShiftPrivacy.joint (ShiftPrivacy.sinResult b q) := by
  let g := ShiftPrivacy.sinResult b q
  refine Eq.trans ?_ (PMF.bind_comm (uniformOfFintype (BitVec l))
    (uniformOfFintype (Rows 64)) (fun r m => PMF.pure ((r, g m - r),m))).symm
  conv_rhs => rw [← ShiftPrivacy.sum_uniform u, PMF.bind_map]
  rfl

private theorem term_mask (p : Bool) (t : Rows w) :
    (uniformOfFintype (Rows w)).map (fun u => atSide p u (other t u)) =
      uniformOfFintype (Rows w) := by
  cases p with
  | false => exact PMF.map_id _
  | true =>
    exact uniformOfFintype_map_equiv (Equiv.mk (other t) (other t) (invol t) (invol t))

/-- Retain a party's first multiplication reply in every row, in addition
to the local sums. Thus neither term of the local sum needs to be hidden.
The right side starts with two independent party-zero term masks. -/
theorem alg6_terms (b : Tables.Sin.Params n d l) (p : Bool) (q : Pair (n+1)) :
    (service (sinPlan b) p q).pmf.map (fun z => ((z.1, z.2.1.2.1), z.2.1.2.2.2.1)) =
      ((uniformOfFintype (Rows 64)).bind fun u =>
        ((uniformOfFintype (Rows 64)).bind fun v =>
          let m := fun i => v i + u i
          (uniformOfFintype (BitVec l)).map fun r =>
            ((r, ShiftPrivacy.sinResult b q m - r), m)).map fun z =>
          (observe (sinPlan b) p q z,
            atSide p u (other (fun i => (Tables.Sin.terms b q i).1) u))) := by
  let t := fun i => (Tables.Sin.terms b q i).1
  let j := ShiftPrivacy.joint ((sinPlan b).result q)
  have aux (u : Rows 64) :
      (ShiftPrivacy.joint (ShiftPrivacy.sinResult b q)).map (fun z =>
        (observe (sinPlan b) p q z, atSide p u (other t u))) =
        j.map (fun z => (z, atSide p u (other t u))) := by
    conv_rhs => unfold j; rw [← reorient (sinPlan b) p q, PMF.map_comp]
    rfl
  simp only [terms_fixed]
  refine Eq.trans ?_ (congrArg (PMF.bind (uniformOfFintype (Rows 64))) (funext aux)).symm
  refine Eq.trans ?_ (PMF.bind_comm (uniformOfFintype (Rows 64)) j
    (fun u z => PMF.pure (z, atSide p u (other t u)))).symm
  rw [service_pmf, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  change _ = (uniformOfFintype (Rows 64)).map (fun u => (z, atSide p u (other t u)))
  have h := congrArg (PMF.map (fun u => (z,u))) (term_mask p t)
  rw [PMF.map_comp] at h
  refine Eq.trans ?_ h.symm
  simp only [sinPlan, Draw.pmf_bind, sample_pmf, Draw.pmf,
    PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rfl

/-- Concatenating a local output and fresh high bits reconstructs a wide
LUT reply. In particular, the low bits are never sampled a second time. -/
def wide (h : l ≤ w) : BitVec l × BitVec (w-l) ≃ BitVec w where
  toFun t := (t.2 ++ t.1).cast (Nat.sub_add_cancel h)
  invFun v := (v.extractLsb' 0 l, v.extractLsb' l (w-l))
  left_inv t := by
    simp only [BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right]
  right_inv v := by
    dsimp only
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
    rw [BitVec.extractLsb'_eq_cast (by omega)]
    simp

theorem wide_low (h : l ≤ w) (x : BitVec l) (y : BitVec (w-l)) :
    (wide h (x,y)).setWidth l = x := by
  change ((y ++ x).cast (Nat.sub_add_cancel h)).setWidth l = _
  rw [BitVec.setWidth_cast, BitVec.setWidth_append_eq_right]

private theorem word_invol (x m : BitVec w) : x - (x - m) = m :=
  congrFun (invol (fun _ => x) (fun _ => m)) 0

private theorem narrow_sub (h : l ≤ w) (x y : BitVec w) :
    (x-y).setWidth l = x.setWidth l - y.setWidth l := by
  have he : (x-y).setWidth l + y.setWidth l = x.setWidth l := by
    rw [← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]
  rw [← he, BitVec.add_sub_cancel]

/-- The wide reply is sampled uniformly for party zero. For party one we
first change variables to its own wide share and its own low share. This
preserves the correlation with both output shares even across a borrow. -/
theorem lookup_joint (h : l ≤ w) (p : Bool) (v : BitVec w) (F : Pair l → BitVec w → A) :
    ((uniformOfFintype (BitVec l)).bind fun r =>
      let o := share r (v.setWidth l)
      (uniformOfFintype (BitVec (w-l))).map fun hi =>
        F o (wide h (atSide p o.1 o.2, hi))) =
    (uniformOfFintype (BitVec w)).map (fun t =>
      F (t.setWidth l, (v-t).setWidth l) (atSide p t (v-t))) := by
  cases p with
  | false =>
    refine Eq.trans ?_ (uniformOfFintype_bind_bind_equiv (wide h) (fun t =>
      PMF.pure (F (t.setWidth l, (v-t).setWidth l) t)))
    simp only [wide_low, narrow_sub h]
    rfl
  | true =>
    conv_lhs =>
      rw [← Study.Upstream.Sharing.uniform_mask l (v.setWidth l), PMF.bind_map]
    conv_rhs =>
      rw [← Study.Upstream.Sharing.uniform_mask w v, PMF.map_comp]
    simp only [share, atSide, Function.comp_def, word_invol, ↓reduceIte]
    refine Eq.trans ?_ (uniformOfFintype_bind_bind_equiv (wide h) (fun t =>
      PMF.pure (F ((v-t).setWidth l, t.setWidth l) t)))
    simp only [wide_low, narrow_sub h]
    rfl

/-- Algorithm 4's complete wide local LUT reply, local row shares and
both final outputs have the direct ideal-gate law. The observed party
retains the high bits early and obtains the low bits at completion. -/
theorem alg4_full (b : Tables.Exp.Params μ f d l) (p : Bool) (q : Pair (f+3)) :
    (service (expPlan b) p q).pmf.map (fun z =>
      ((z.1, z.2.1.2.1), wide b.outputFits (z.2.2, z.2.1.2.2.2))) =
      ((uniformOfFintype (Fin 3 → Tables.Exp.Full μ)).bind fun m =>
        let v := Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry b q) m q
        (uniformOfFintype (BitVec (2*μ+2+d))).map fun t =>
          (observe (expPlan b) p q ((t.setWidth l, (v-t).setWidth l), m),
            atSide p t (v-t))) := by
  let F := fun (m : Fin 3 → Tables.Exp.Full μ) (o : Pair l) (t : BitVec (2*μ+2+d)) =>
    (observe (expPlan b) p q (o,m), t)
  let G := fun (r : BitVec l) (m : Fin 3 → Tables.Exp.Full μ) =>
    let o := share r (ShiftPrivacy.expResult b q m)
    (uniformOfFintype (BitVec (2*μ+2+d-l))).map fun hi =>
      F m o (wide b.outputFits (atSide p o.1 o.2, hi))
  refine Eq.trans ?_ ((PMF.bind_comm (uniformOfFintype (BitVec l))
    (uniformOfFintype (Fin 3 → Tables.Exp.Full μ)) G).trans ?_)
  · rw [service_pmf, PMF.map_bind, ← reorient (expPlan b) p q, PMF.bind_map,
      ShiftPrivacy.joint, PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext r
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext m
    simp only [expPlan, Draw.pmf_bind, uniform_pmf_eq, Draw.pmf, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    rfl
  · apply congrArg (PMF.bind _)
    funext m
    exact lookup_joint b.outputFits p
      (Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry b q) m q) (F m)

end Study.GEO.ShiftLeak
