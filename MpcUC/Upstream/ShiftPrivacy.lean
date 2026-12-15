import MpcUC.GeoTables
import MpcUC.Upstream.Distribution
import CslibFrontier.Probability.PMF.Uniform

/-!
# GEO Algorithms 4 and 6: an obstruction for the literal local shifts

Fix the entire input, including the observed party's submitted share. A party
retains its full-width shares of the three rows before the local shifts.
The final ideal lookup (or sign extension) independently refreshes its output
share. The caller gets *both* output shares. Even giving a simulator the
fixed input as a parameter, its view sampled from its own output share alone
must preserve correlations with the caller's pair.

This is an offline projected-view test under fresh independent masks. It
does not grant the adversary the other party's output, and does not refute
a model that hides the reconstructed output from the environment.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.ShiftPrivacy
open Cslib.Probability.PMF
open PortUC.Shared (Pair)

variable {l w k n f μ d : Nat} {M : Type} [Fintype M] [Nonempty M]

/-- The first output share is an independent mask, and the local row
tape is uniform. The order of independent sampling is immaterial. -/
def joint (g : M → BitVec l) : PMF (Pair l × M) :=
  (uniformOfFintype (BitVec l)).bind fun r =>
    (uniformOfFintype M).map fun m => ((r, g m - r), m)

/-- The ideal side uses exactly the real marginal of both output shares.
A simulator can be an arbitrary probabilistic kernel, chosen separately
for each fixed input. It sees only the first output share at runtime. -/
def Simulatable (g : M → BitVec l) : Prop :=
  ∃ S : BitVec l → PMF M, joint g =
    ((joint g).map Prod.fst).bind fun o => (S o.1).map (o, ·)

theorem joint_support (g : M → BitVec l) (r y : BitVec l) (m : M) :
    ((r,y),m) ∈ (joint g).support ↔ y = g m - r := by
  simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    mem_support_uniformOfFintype, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
    rfl
  · intro h
    exact ⟨r, m, ⟨rfl, h.symm⟩, rfl⟩

/-- If the full tape fixes the reconstructed value, a simulator from a
fresh local output can reproduce this joint law exactly iff the value
is independent of the tape. No finite-coin or runtime assumption on S. -/
theorem simulatable_iff (g : M → BitVec l) :
    Simulatable g ↔ ∀ m t, g m = g t := by
  constructor
  · rintro ⟨S, hs⟩ m t
    have possible (a : M) : (((0 : BitVec l), g a - 0), a) ∈ (joint g).support :=
      (joint_support g _ _ _).mpr rfl
    have visible : m ∈ (S 0).support := by
      have hp := possible m
      rw [hs, PMF.mem_support_bind_iff] at hp
      obtain ⟨o, _, h⟩ := hp
      obtain ⟨u, hu, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      change (o, u) = ((0, g m - 0), m) at he
      cases he
      exact hu
    have mixed : (((0 : BitVec l), g t - 0), m) ∈ (joint g).support := by
      rw [hs, PMF.mem_support_bind_iff]
      exact ⟨(0, g t - 0), (PMF.mem_support_map_iff _ _ _).mpr ⟨_, possible t, rfl⟩,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨m, visible, rfl⟩⟩
    have eq := (joint_support g _ _ _).mp mixed
    simpa using eq.symm
  · intro hc
    obtain ⟨m⟩ := (inferInstance : Nonempty M)
    refine ⟨fun _ => uniformOfFintype M, ?_⟩
    have eg : g = fun _ => g m := funext fun t => hc t m
    rw [eg]
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext r
    rw [show (fun _ : M => (r, g m - r)) = Function.const M (r, g m - r) from rfl,
      PMF.map_const, PMF.pure_bind]

open Shift

/-- Every discarded low bit of the unshifted row is set. For k=0 this
holds automatically. -/
def Saturated (k : Nat) (x : BitVec w) : Prop :=
  x.toInt % divisor k = divisor k - 1

private theorem modulus_pos (k : Nat) : 0 < divisor k := by
  unfold divisor
  positivity

private theorem carry_test (hk : k ≤ w) (x m : BitVec w) :
    carry k m (x-m) = 1 ↔ x.toInt % divisor k < m.toInt % divisor k := by
  rw [carry_iff hk, BitVec.add_comm, BitVec.sub_add_cancel]

theorem carry_free_iff (hk : k ≤ w) (hw : 0 < w) (x : BitVec w) :
    (∀ m, carry k m (x-m) = 0) ↔ Saturated k x := by
  have hp := modulus_pos k
  constructor
  · intro h
    have top : (BitVec.allOnes w).toInt % divisor k = divisor k - 1 := by
      rw [BitVec.toInt_allOnes, ite_eq_left hw, ← Int.add_emod_right]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have small := Int.emod_lt_of_pos x.toInt hp
    have e := carry_test hk x (BitVec.allOnes w)
    rw [h, top] at e
    unfold Saturated
    omega
  · intro sat m
    have small := Int.emod_lt_of_pos m.toInt hp
    have e := carry_test hk x m
    unfold Saturated at sat
    have h : carry k m (x-m) ≠ 1 := fun he => by have := e.mp he; omega
    unfold carry at *
    split <;> omega

private theorem floor_ne (hl : 0 < l) (v : Int) :
    BitVec.ofInt l (v - 1) ≠ BitVec.ofInt l v := by
  intro h
  have ne : (1#l : BitVec l) ≠ 0 := by
    intro hz
    have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_one hl] at h1
    exact Nat.one_ne_zero h1
  have h' := congrArg (fun t => t - BitVec.ofInt l v) h
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.sub_self, BitVec.ofInt_neg] at h'
  apply ne
  exact BitVec.neg_inj.mp (h'.trans (BitVec.neg_zero l).symm)

/-- A local right shift has no tape dependence precisely on saturated rows.
The test uses just a zero mask and the masks that generate a discarded carry. -/
theorem shift_iff (hl : 0 < l) (hk : k ≤ w) (hw : 0 < w) (x : BitVec w)
    (g : (Fin 3 → BitVec w) → BitVec l) (j : Fin 3)
    (hg : ∀ m, g m = BitVec.ofInt l (floorValue k x - carry k (m j) (x - m j))) :
    Simulatable g ↔ Saturated k x := by
  rw [simulatable_iff, ← carry_free_iff hk hw]
  constructor
  · intro hc m
    have e := hc (fun _ => m) (fun _ => 0)
    have z : carry k 0 (x - 0) = 0 := by
      have notone : carry k 0 (x - 0) ≠ 1 := by
        rw [Ne, carry_test hk]
        simpa using Int.emod_nonneg x.toInt (ne_of_gt (modulus_pos k))
      unfold carry at *
      split <;> omega
    rw [hg, hg, z, Int.sub_zero] at e
    by_contra hn
    have h : carry k m (x-m) = 1 := by
      unfold carry at *
      split <;> omega
    rw [h] at e
    exact floor_ne hl _ e
  · intro hc m t
    rw [hg, hg, hc, hc]


/-- Algorithm 4, retaining the actual local shifts and final narrowing.
The tape is party zero's three independently masked full product shares. -/
def expResult (a : Tables.Exp.Params μ f d l) (q : Pair (f+3))
    (m : Fin 3 → Tables.Exp.Full μ) : BitVec l :=
  (Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry a q) m q).setWidth l

theorem alg4_iff (a : Tables.Exp.Params μ f d l) (q : Pair (f+3)) (hl : 0 < l) :
    Simulatable (expResult a q) ↔
      Saturated (52-d) (Tables.Exp.entry a q (Tables.slot q)) :=
  shift_iff hl (by omega) (by omega) _ _ _ (Tables.Exp.algorithm4 a q)

/-- Algorithm 6, retaining the local shifts, lookup and sign extension.
The local pre-shift row share is the sum of the party's two term shares. -/
def sinResult (a : Tables.Sin.Params n d l) (q : Pair (n+1))
    (m : Fin 3 → BitVec 64) : BitVec l :=
  (Tables.shifted (5+d) (58-d) (Tables.Sin.entry a q) m q).signExtend l

theorem alg6_iff (a : Tables.Sin.Params n d l) (q : Pair (n+1)) :
    Simulatable (sinResult a q) ↔
      Saturated (58-d) (Tables.Sin.entry a q (Tables.slot q)) := by
  let g := fun m => Tables.shifted (5+d) (58-d) (Tables.Sin.entry a q) m q
  have trans : Simulatable (sinResult a q) ↔ Simulatable g := by
    rw [simulatable_iff, simulatable_iff]
    constructor
    · intro eq m t
      have h := congrArg BitVec.toInt (eq m t)
      simp only [sinResult, BitVec.toInt_signExtend_of_le a.outputFits] at h
      exact BitVec.toInt_inj.mp h
    · intro eq m t
      exact congrArg (BitVec.signExtend l) (eq m t)
  rw [trans]
  exact shift_iff (by omega) (by omega) (by omega) _ _ _ fun m =>
    Tables.shifted_exact _ _ _ (by have := a.shiftFits; omega)

/-- At zero shares the selected row is zero. Only the encodings at
this point matter. These hypotheses are the exact values 1, 1 at scales
10 and 32 for every positive exponential base. -/
theorem exp_zero (a : Tables.Exp.Params 13 12 12 20)
    (local_one : a.localFactor 0 = 1024) (corr_one : a.correction 0 = 4294967296) :
    ¬ Simulatable (expResult a (0,0)) := by
  rw [alg4_iff _ _ (by decide)]
  have sel : Tables.slot (n:=14) (0,0) = 0 := by decide +kernel
  rw [sel]
  simp only [Tables.Exp.entry, Tables.Exp.product, local_one, corr_one]
  unfold Saturated
  decide +kernel

/-- At zero shares the exact sine and cosine encodings in row zero
give the full entry 0. The discarded low bits are all zero. -/
theorem sin_zero (a : Tables.Sin.Params 15 12 17)
    (local_zero : a.sinWord 0 = 0) (corr_zero : a.sinCorr 0 = 0) :
    ¬ Simulatable (sinResult a (0,0)) := by
  rw [alg6_iff]
  have sel : Tables.slot (n:=15) (0,0) = 0 := by decide +kernel
  rw [sel]
  have e : Tables.Sin.entry a (0,0) 0 = 0 := by
    simp only [Tables.Sin.entry, Tables.Sin.terms, Tables.Sin.products, local_zero, corr_zero]
    simp
  rw [e]
  unfold Saturated
  decide +kernel

private theorem narrow_sub (h : l ≤ w) (x y : BitVec w) :
    (x-y).setWidth l = x.setWidth l - y.setWidth l := by
  have he : (x-y).setWidth l + y.setWidth l = x.setWidth l := by
    rw [← BitVec.setWidth_add _ _ h, BitVec.sub_add_cancel]
  rw [← he, BitVec.add_sub_cancel]

/-- Narrowing a fresh lookup mask preserves uniformity. -/
theorem narrow_uniform (h : l ≤ w) :
    (uniformOfFintype (BitVec w)).map (BitVec.setWidth l) = uniformOfFintype (BitVec l) := by
  let ν := uniformOfFintype (BitVec l)
  let ρ := uniformOfFintype (BitVec w)
  let μ := ρ.map (BitVec.setWidth l)
  have left (x : BitVec l) : μ.map (fun r => x - r) = μ := by
    have e := congrArg (PMF.map (BitVec.setWidth l))
      (Study.Upstream.Sharing.uniform_mask w (x.setWidth w))
    rw [PMF.map_comp] at e
    rw [show μ = ρ.map (BitVec.setWidth l) from rfl, PMF.map_comp]
    simpa only [Function.comp_def, narrow_sub h, BitVec.setWidth_setWidth_of_le _ h,
      BitVec.setWidth_eq] using e
  have right (r : BitVec l) : ν.map (fun x => x - r) = ν :=
    uniformOfFintype_map_equiv (Equiv.mk (fun x => x-r) (fun x => x+r)
      (fun x => BitVec.sub_add_cancel x r) (fun x => BitVec.add_sub_cancel x r))
  have eq := PMF.bind_comm ν μ (fun x r => PMF.pure (x - r))
  change (ν.bind fun x => μ.map (fun r => x - r)) =
    (μ.bind fun r => ν.map (fun x => x - r)) at eq
  simpa only [left, right, PMF.bind_const] using eq

private theorem tape_first (g : M → BitVec l) :
    joint g = (uniformOfFintype M).bind fun m =>
      (uniformOfFintype (BitVec l)).map fun r => ((r, g m - r), m) :=
  PMF.bind_comm _ _ (fun r m => PMF.pure ((r, g m - r), m))

/-- Algorithm 4 first executes the ideal LUT at the intermediate width
and narrows each party's reply separately. The observed row tape is
unchanged by the lookup. -/
theorem alg4_joint (a : Tables.Exp.Params μ f d l) (q : Pair (f+3)) :
    ((uniformOfFintype (Fin 3 → Tables.Exp.Full μ)).bind fun m =>
      let v := Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry a q) m q
      (uniformOfFintype (BitVec (2*μ+2+d))).map fun r =>
        ((r.setWidth l, (v-r).setWidth l), m)) = joint (expResult a q) := by
  rw [tape_first]
  apply congrArg (PMF.bind _)
  funext m
  rw [← narrow_uniform a.outputFits, PMF.map_comp]
  simp only [Function.comp_def, narrow_sub a.outputFits, expResult]

/-- The two independent vectors of masked 64-bit products are added
locally. For any fixed first vector the resulting row shares are uniform. -/
theorem sum_uniform (u : Fin 3 → BitVec w) :
    (uniformOfFintype (Fin 3 → BitVec w)).map (fun v i => v i + u i) =
      uniformOfFintype (Fin 3 → BitVec w) := by
  let e : (Fin 3 → BitVec w) ≃ (Fin 3 → BitVec w) :=
    ⟨fun v i => v i + u i, fun v i => v i - u i,
      fun v => funext fun i => BitVec.add_sub_cancel (v i) (u i),
      fun v => funext fun i => BitVec.sub_add_cancel (v i) (u i)⟩
  exact uniformOfFintype_map_equiv e

/-- Algorithm 6 sums the two ideal multiplication replies in every row
before shifting. Keep this local sum in the view and use fresh shares
of the sign-extended result. Intermediate LUT replies are projected out. -/
theorem alg6_joint (a : Tables.Sin.Params n d l) (q : Pair (n+1)) :
    ((uniformOfFintype (Fin 3 → BitVec 64)).bind fun u =>
      (uniformOfFintype (Fin 3 → BitVec 64)).bind fun v =>
        let m := fun i => v i + u i
        (uniformOfFintype (BitVec l)).map fun r =>
          ((r, sinResult a q m - r), m)) = joint (sinResult a q) := by
  refine Eq.trans ?_ (PMF.bind_const (uniformOfFintype (Fin 3 → BitVec 64))
    (joint (sinResult a q)))
  apply congrArg (PMF.bind _)
  funext u
  conv_rhs => rw [tape_first, ← sum_uniform u, PMF.bind_map]
  rfl

end Study.GEO.ShiftPrivacy
