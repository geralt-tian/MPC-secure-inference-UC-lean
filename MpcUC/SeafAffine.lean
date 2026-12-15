import MpcUC.FixedPoint
import MpcUC.SeafPrecision

/-!
SEAF Algorithm 5. The caller chooses the tables and the rounding kernel.
In particular, specifying only the set {0,1} would not determine an
ideal output law. All subcalls use independently masked additive shares.
-/
set_option autoImplicit false
namespace Study.SEAF.Affine
open PortUC Precision
open PortUC.Shared (Pair)

structure Params (g : Grid) (p : Config) where
  table : Nat → Row
  validRows : ∀ i, valid p (table i)
  ha : p.fa ≤ g.f
  hd : p.fd ≤ g.f
  /-- The only additional (possibly biased) coin of ideal AppTR. -/
  noise : Int → Draw Bool

variable {g : Grid} {p : Config} (a : Params g p)

def x (q : Pair g.bits) := (q.1 + q.2).toInt

/-- P₀ alone adds the public offset before both parties locally reduce. -/
def lowPair (q : Pair g.bits) : Pair g.h :=
  let c := if g.negative then BitVec.ofInt g.bits (2^g.h) else 0
  ((q.1 + c).setWidth g.h, q.2.setWidth g.h)

def idx (q : Pair g.bits) : BitVec g.s :=
  let z := lowPair (g:=g) q
  BitVec.ofNat g.s ((z.1 + z.2).toNat / 2^(g.h-g.s))

theorem low_exact (q : Pair g.bits) :
    (lowPair (g:=g) q).1 + (lowPair (g:=g) q).2 =
      BitVec.ofInt g.h (x (g:=g) q) := by
  simp only [lowPair, x]
  rw [← FixedPoint.low (Nat.le_of_lt g.hw), BitVec.ofInt_toInt]
  rw [BitVec.setWidth_add _ _ (Nat.le_of_lt g.hw),
      BitVec.setWidth_add _ _ (Nat.le_of_lt g.hw)]
  have z : (if g.negative then BitVec.ofInt g.bits (2^g.h) else 0).setWidth g.h = 0 := by
    split
    · rw [FixedPoint.low (Nat.le_of_lt g.hw)]
      apply BitVec.eq_of_toNat_eq
      simp
    · simp
  rw [z]
  simp

theorem index_exact (q : Pair g.bits) :
    (idx (g:=g) q).toNat = index g (x (g:=g) q) := by
  simp only [idx, low_exact, BitVec.toNat_ofNat]
  have bd := (BitVec.ofInt g.h (x (g:=g) q)).isLt
  have fit : (BitVec.ofInt g.h (x (g:=g) q)).toNat / 2^(g.h-g.s) < 2^g.s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)), Nat.mul_comm,
        Nat.pow_sub_mul_pow _ g.hs]
    exact bd
  rw [Nat.mod_eq_of_lt fit]
  simp [BitVec.toNat_ofInt, index, width]

def row (q : Pair g.bits) := a.table (idx (g:=g) q).toNat

def mul (q : Pair g.bits) : BitVec (p.fa+g.bits+1) :=
  let slope := BitVec.ofInt (p.fa+1) (row a q).a
  BitVec.ofInt _ (slope.toInt * x (g:=g) q)

theorem mul_exact (q : Pair g.bits) :
    (mul a q).toInt = (row a q).a * x (g:=g) q := by
  have hr : valid p (row a q) := a.validRows _
  have h (n : Nat) (hn : n > 0) (v : BitVec n) (u : BitVec (p.fa+1)) :
      (BitVec.ofInt (p.fa+n+1) (u.toInt*v.toInt)).toInt = u.toInt*v.toInt := by
    cases n with
    | zero => omega
    | succ k => exact FixedPoint.product p.fa k u v
  unfold mul x
  rw [h _ (Nat.lt_of_le_of_lt (Nat.zero_le g.h) g.hw),
    BitVec.toInt_ofInt_eq_self (by omega) (Int.le_of_lt hr.1.1) hr.1.2]

def extend (d : Int) : BitVec g.bits :=
  ((BitVec.ofInt (g.f+1)
    ((BitVec.ofInt (p.fd+1) d).toInt * 2^(g.f-p.fd))).signExtend g.bits)

theorem extend_exact (q : Pair g.bits) :
    extend (g:=g) (p:=p) (row a q).d =
    BitVec.ofInt g.bits ((row a q).d * 2^(g.f-p.fd)) := by
  have hr : valid p (row a q) := a.validRows _
  have hd := hr.2
  have z : 0 < (2:Int)^(g.f-p.fd) := Int.pow_pos (by decide)
  have l := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hd.1) (Int.le_of_lt z)
  have u := Int.mul_lt_mul_of_pos_right hd.2 z
  rw [Int.neg_mul, ← Int.pow_add, Nat.add_sub_of_le a.hd] at l
  rw [← Int.pow_add, Nat.add_sub_of_le a.hd] at u
  unfold extend
  rw [BitVec.toInt_ofInt_eq_self (by omega) (Int.le_of_lt hd.1) hd.2]
  have h (x : Int) (hlo : -2^g.f ≤ x) (hhi : x < 2^g.f) :
      (BitVec.ofInt (g.f+1) x).signExtend g.bits = BitVec.ofInt g.bits x := by
    let y := (BitVec.ofInt (g.f+1) x).signExtend g.bits
    have hy : y.toInt = x := by
      unfold y
      rw [BitVec.toInt_signExtend_of_le g.fw, BitVec.toInt_ofInt_eq_self (by omega) hlo hhi]
    exact (BitVec.ofInt_toInt (x:=y)).symm.trans (congrArg (BitVec.ofInt g.bits) hy)
  exact h _ l u

abbrev Tape (g : Grid) (p : Config) := BitVec g.s × BitVec (p.fa+1) × BitVec (p.fd+1) ×
  BitVec (p.fa+g.bits+1) × BitVec (g.bits+1)

def delta (b : Bool) : Int := if b then 1 else 0

/-- In order: reduced index, slope, intercept, full product, approximate
truncation. The sign-extended intercept is the sixth fresh reply. -/
def gates (q : Pair g.bits) (b : Bool) : Tape g p × BitVec g.bits :=
  let r := row a q
  let y := mul a q
  let tr := BitVec.ofInt (g.bits+1) (y.toInt / 2^p.fa + delta b)
  ((idx (g:=g) q, BitVec.ofInt _ r.a, BitVec.ofInt _ r.d, y, tr),
    extend (g:=g) (p:=p) r.d)

def reduced (r : Tape g p) := r.2.2.2.2.setWidth g.bits

def result (q : Pair g.bits) (b : Bool) : BitVec g.bits :=
  (gates a q b).2 + reduced (gates a q b).1

theorem algorithm5 (q : Pair g.bits) (b : Bool) :
    result a q b = BitVec.ofInt g.bits
      (affine g p (a.table (index g (x (g:=g) q))) (x (g:=g) q) (delta b)) := by
  simp only [result, gates, reduced, extend_exact, FixedPoint.low (Nat.le_succ g.bits),
    mul_exact]
  simp only [row, index_exact, affine]
  rw [← BitVec.ofInt_add]
  congr 1
  omega

def post (q o : Pair g.bits) : Prop :=
  ∃ b, o.1 + o.2 = BitVec.ofInt g.bits
    (affine g p (a.table (index g (x (g:=g) q))) (x (g:=g) q) (delta b))

def program : Shared.Plan (Pair g.bits) (BitVec g.bits) (Tape g p) g.bits where
  input p q := Shared.atSide p q.1 q.2
  values q := (a.noise (mul a q).toInt).bind fun b => .pure (gates a q b)
  offset := reduced
  linear t r := by
    change r.2.2.2.2.setWidth g.bits + (t.2.2.2.2-r.2.2.2.2).setWidth g.bits =
      t.2.2.2.2.setWidth g.bits
    rw [← BitVec.setWidth_add _ _ (Nat.le_succ _), BitVec.add_comm, BitVec.sub_add_cancel]
  post := post a
  valid := by
    intro q
    simp only [Draw.all_bind, Draw.All]
    generalize a.noise _ = coins
    induction coins with
    | coin _ _ l r => exact ⟨l,r⟩
    | pure b =>
      intro m
      refine ⟨b, ?_⟩
      rw [BitVec.add_comm m, BitVec.sub_add_cancel]
      exact algorithm5 a q b

def spec := Shared.spec (program a)
def service := Shared.real (program a)

theorem accepted : Certified (spec a) (service a) := Shared.accepted _

def fitted {target : Int → Int} {ps : List Config} {ε : Nat}
    (selected : choose g target ε ps = some p) (noise : Int → Draw Bool) : Params g p :=
  ⟨fit g target p, fun i => (row_minimax g target p i).1,
    (chosen_feasible selected).2.2.1, (chosen_feasible selected).2.2.2.2.1, noise⟩

theorem fitted_error {target : Int → Int} {ps : List Config} {ε : Nat}
    (selected : choose g target ε ps = some p) (noise : Int → Draw Bool)
    (q : Pair g.bits) (b : Bool)
    (inside : left g ≤ x (g:=g) q ∧ x (g:=g) q < left g + 2^g.h)
    (fits : ∀ v : Int, (v - target (x (g:=g) q)).natAbs ≤ ε+1 →
       -2^(g.bits-1) ≤ v ∧ v < 2^(g.bits-1)) :
    ((result (fitted selected noise) q b).toInt - target (x (g:=g) q)).natAbs ≤ ε+1 := by
  have h := chosen_error selected _ (delta b) inside (by unfold delta; split <;> omega)
  rw [algorithm5]
  simp only [fitted]
  rw [BitVec.toInt_ofInt_eq_self
    (Nat.lt_of_le_of_lt (Nat.zero_le g.h) g.hw) (fits _ h).1 (fits _ h).2]
  exact h

end Study.SEAF.Affine
