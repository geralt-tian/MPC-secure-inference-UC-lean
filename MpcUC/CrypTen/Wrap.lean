import MpcUC.Authoring

/-!
# CrypTen, two-party wrap count

Algorithm 1 of the NeurIPS 2021 supplement, §A.1.1, uses unsigned
representatives modulo Q = 2^w. The exact comparison η is retained.

An ideal dealer supplies fresh independent r₀, r₁ and an additive sharing
of θᵣ with an independent uniform first share. Both masked shares are
opened. This is the early stage. An ideal comparison supplies a fresh
additive sharing of η at completion. Each party computes its output
locally and party zero includes the public θ_z. The proof concerns this
two-stage hybrid, with no separate scheduling of the two opening messages.
-/
set_option autoImplicit false
namespace CrypTen.Wrap
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Shares (w : Nat) := BitVec w × BitVec w
variable {w : Nat}

def total (q : Shares w) : BitVec w := q.1 + q.2

def opened (q r : Shares w) : Shares w := (r.1 + q.1, r.2 + q.2)

def carry (a b : BitVec w) : Nat :=
  if 2^w ≤ a.toNat + b.toNat then 1 else 0

theorem carry_eq (a b : BitVec w) :
    (a + b).toNat + 2^w * carry a b = a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add, carry]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.mul_one]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero]

/-- The wrap of two unsigned words is the comparison of the sum
reduced modulo Q with its first addend. -/
theorem carry_compare (a b : BitVec w) :
    carry a b = if (a + b).toNat < a.toNat then 1 else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add, carry]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

theorem opened_total (q r : Shares w) :
    total (opened q r) = total r + total q := by
  simp only [total, opened]
  ac_rfl

/-- Natural-number form of θₓ + θᵣ + η = θ_z + β₀ + β₁. -/
theorem count (q r : Shares w) :
    carry q.1 q.2 + carry r.1 r.2 + carry (total r) (total q) =
    carry (opened q r).1 (opened q r).2 + carry r.1 q.1 + carry r.2 q.2 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w)
  have hz := carry_eq (opened q r).1 (opened q r).2
  rw [show (opened q r).1 + (opened q r).2 = total r + total q from opened_total q r] at hz
  have h0 := carry_eq r.1 q.1
  have h1 := carry_eq r.2 q.2
  have hq := carry_eq q.1 q.2
  have hr := carry_eq r.1 r.2
  have he := carry_eq (total r) (total q)
  simp only [opened, total, Nat.mul_add] at hz he ⊢
  omega

def theta (q : Shares w) : BitVec w := BitVec.ofNat w (carry q.1 q.2)
def beta (x r : BitVec w) : BitVec w := BitVec.ofNat w (carry r x)
def eta (q r : Shares w) : BitVec w :=
  BitVec.ofNat w (if (total (opened q r)).toNat < (total r).toNat then 1 else 0)

/-- The encoded count represents the actual carry. -/
theorem theta_toNat (q : Shares w) : (theta q).toNat = carry q.1 q.2 := by
  rw [theta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have ha := q.1.isLt
  have hb := q.2.isLt
  unfold carry
  split <;> omega

theorem ring_count (q r : Shares w) :
    theta q + theta r + eta q r =
      theta (opened q r) + beta q.1 r.1 + beta q.2 r.2 := by
  have eq := congrArg (BitVec.ofNat w) (count q r)
  rw [carry_compare (total r) (total q), ← opened_total q r] at eq
  simpa only [theta, beta, eta, BitVec.ofNat_add] using eq

def fresh (y m : BitVec w) : Shares w := (m, y - m)

/-- βᵢ − [θᵣ]ᵢ plus the public term on party zero. -/
def base (p : Bool) (x r t : BitVec w) (z : Shares w) : BitVec w :=
  (if p then 0 else theta z) + beta x r - t

def outputs (q r : Shares w) (t e : BitVec w) : Shares w :=
  let z := opened q r
  let tr := fresh (theta r) t
  let cmp := fresh (eta q r) e
  (base false q.1 r.1 tr.1 z - cmp.1, base true q.2 r.2 tr.2 z - cmp.2)

/-- All dealer and comparison masks give the exact carry. -/
theorem reconstruct (q r : Shares w) (t e : BitVec w) :
    total (outputs q r t e) = theta q := by
  have h := ring_count q r
  simp only [total, outputs, fresh, base, ↓reduceIte, Bool.false_eq_true]
  grind

theorem reconstruct_nat (q r : Shares w) (t e : BitVec w) :
    (total (outputs q r t e)).toNat = carry q.1 q.2 := by
  rw [reconstruct, theta_toNat]

/-! ## Staged simulation -/

def post (q o : Shares w) : Prop := total o = theta q

def sample (q : Shares w) : Draw (Shares w) :=
  (uniform w).bind fun m => .pure (fresh (theta q) m)

def contract (w : Nat) : Contract (BitVec w) (Shares w) (BitVec w) where
  inputs := Inputs.pair _
  sample := sample
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, post, total, fresh]
    generalize uniform w = d
    induction d with
    | pure r => exact (BitVec.add_comm r _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

/-- The real draws are (r₀, r₁, [θᵣ]₀). The simulator instead uses
(z₀, z₁, [θᵣ]ᵢ). The same independent uniform sampler serves both. -/
abbrev Tape (w : Nat) := Shares w × BitVec w

def coins (w : Nat) : Draw (Tape w) :=
  (uniform w).bind fun a => (uniform w).bind fun b =>
    (uniform w).bind fun t => .pure ((a,b),t)

def reindex (p : Bool) (q : Shares w) (k : Tape w) : Tape w :=
  (opened q k.1, Contract.own p (fresh (theta k.1) k.2))

theorem reindex_uniform (p : Bool) (q : Shares w) (f : Tape w → Rat) :
    (coins w).expect (fun k => f (reindex p q k)) = (coins w).expect f := by
  simp only [coins, Draw.expect_bind, Draw.expect, reindex, opened]
  rw [← uniform_add q.1 (fun a => (uniform w).expect fun b =>
      (uniform w).expect fun t => f ((a,b),t))]
  apply Draw.congr
  intro a
  rw [← uniform_add q.2 (fun b => (uniform w).expect fun t => f ((a+q.1,b),t))]
  apply Draw.congr
  intro b
  cases p
  · rfl
  · exact uniform_sub (theta (a,b)) fun t => f ((a+q.1,b+q.2),t)

structure Early (w : Nat) where
  input : BitVec w
  mask : BitVec w
  thetaShare : BitVec w
  localCarry : BitVec w
  openedShares : Shares w
  openedSum : BitVec w
  openedCarry : BitVec w
  deriving DecidableEq, Repr

def record (x r t : BitVec w) (z : Shares w) : Early w :=
  ⟨x, r, t, beta x r, z, total z, theta z⟩

/-- The late record contains the local comparison share and final output. -/
def real (w : Nat) (p : Bool) : Port (Shares w) (Shares w) (Early w) (Shares w) :=
  fun q => (coins w).bind fun k => (uniform w).bind fun e =>
    let x := Contract.own p q
    let r := Contract.own p k.1
    let t := Contract.own p (fresh (theta k.1) k.2)
    let o := outputs q k.1 k.2 e
    let s := Contract.own p (fresh (eta q k.1) e)
    .pure (o, record x r t (opened q k.1), s, Contract.own p o)

/-- The local mask follows from the public opening and the local input.
Only after delivery is the comparison share determined by the output. -/
def simulate (p : Bool) (x : BitVec w) (k : Tape w) :
    Early w × (BitVec w → Shares w) :=
  let r := Contract.own p k.1 - x
  let u := base p x r k.2 k.1
  (record x r k.2 k.1, fun o => (u - o, o))

def plan (w : Nat) (p : Bool) (x : BitVec w) :
    Draw (Early w × (BitVec w → Shares w)) :=
  (coins w).bind fun k => .pure (simulate p x k)

/-- Coupling for a fixed tape and comparison mask. -/
theorem view_eq (p : Bool) (q : Shares w) (k : Tape w) (e : BitVec w) :
    let v := simulate p (Contract.own p q) (reindex p q k)
    let o := outputs q k.1 k.2 e
    (v.1, v.2 (Contract.own p o)) =
      (record (Contract.own p q) (Contract.own p k.1)
        (Contract.own p (fresh (theta k.1) k.2)) (opened q k.1),
       Contract.own p (fresh (eta q k.1) e), Contract.own p o) := by
  cases p <;> simp [simulate, Contract.own, reindex, outputs, opened] <;> grind

/-- Once the early events are fixed, the independent first comparison
share is a one-time pad for the first output. -/
theorem masked_output (q : Shares w) (k : Tape w) (f : Shares w → Rat) :
    (uniform w).expect (fun e => f (outputs q k.1 k.2 e)) = (sample q).expect f := by
  let a := base false q.1 k.1.1 k.2 (opened q k.1)
  simp only [sample, Draw.expect_bind, Draw.expect]
  rw [← uniform_sub a (fun m => f (fresh (theta q) m))]
  apply Draw.congr
  intro e
  apply congrArg f
  refine Prod.ext rfl ?_
  have h := reconstruct q k.1 k.2 e
  change _ = theta q - (outputs q k.1 k.2 e).1
  rw [← h, total, BitVec.add_comm, BitVec.add_sub_cancel]

theorem joint (w : Nat) : (contract w).Matches (real w) (plan w) := by
  intro p q f
  let score := fun (k : Tape w) (o : Shares w) =>
    let v := simulate p (Contract.own p q) k
    f (o, v.1, v.2 (Contract.own p o))
  simp only [real, contract, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ ((coins w).exchange (sample q) score)
  rw [← reindex_uniform p q (fun k => (sample q).expect (score k))]
  apply Draw.congr
  intro k
  rw [← masked_output q k (score (reindex p q k))]
  apply Draw.congr
  intro e
  unfold score
  exact congrArg (fun v => f (outputs q k.1 k.2 e, v)) (view_eq p q k e).symm

theorem certified (w : Nat) : Certified (contract w).spec (real w) :=
  (contract w).certify (joint w)

theorem correct (w : Nat) (p : Bool) : Correct (real w p) post :=
  (certified w).correct p

def operator (w : Nat) : Operator := (contract w).operator (certified w)

theorem secure (w : Nat) : Realizes (operator w).protocol (operator w).ideal :=
  (operator w).realization

theorem honest (κ : Nat) (p : Bool) (q : Shares w) :
    (∃ o, Returns (contract w).inputs (real w) κ p q o) ∧
    (∀ o, Returns (contract w).inputs (real w) κ p q o →
      (total o).toNat = carry q.1 q.2) := by
  obtain ⟨exists_output, ok⟩ := (contract w).honest (correct w) κ p q
  exact ⟨exists_output, fun o h => (congrArg BitVec.toNat (ok o h)).trans (theta_toNat q)⟩

/-! ## Effect of replacing the comparison by zero -/

def skipComparison (q r : Shares w) (t : BitVec w) : Shares w :=
  let z := opened q r
  let tr := fresh (theta r) t
  (base false q.1 r.1 tr.1 z, base true q.2 r.2 tr.2 z)

theorem skip_value (q r : Shares w) (t : BitVec w) :
    total (skipComparison q r t) = theta q + eta q r := by
  have h := ring_count q r
  simp only [total, skipComparison, fresh, base, ↓reduceIte, Bool.false_eq_true]
  grind

theorem skip_correct_iff (q r : Shares w) (t : BitVec w) :
    post q (skipComparison q r t) ↔ (total r).toNat + (total q).toNat < 2^w := by
  have cmp : eta q r = theta (total r, total q) := by
    simp only [eta, theta, carry_compare (total r) (total q), opened_total]
  have e : eta q r = 0 ↔ (total r).toNat + (total q).toNat < 2^w := by
    rw [cmp, ← BitVec.toNat_inj, theta_toNat]
    change carry (total r) (total q) = 0 ↔ _
    rw [carry]
    split <;> omega
  rw [post, skip_value, ← e]
  grind

/-- Modulo 256, the plaintext sum 1 + 255 wraps. The exact algorithm
returns 0 for the input carry while the shortcut returns 1. -/
theorem skip_counterexample :
    let q := (1#8,0#8)
    let r := (255#8,0#8)
    total (outputs q r 73#8 17#8) = 0#8 ∧
    total (skipComparison q r 73#8) = 1#8 ∧ theta q = 0#8 := by decide +kernel


private theorem balance (d : Draw (BitVec w)) (x : BitVec w) :
    (d.expect fun r => ((r + x).toNat : Rat)) +
      2^w * (d.expect fun r => (carry r x : Rat)) =
    (d.expect fun r => (r.toNat : Rat)) + x.toNat := by
  induction d with
  | pure r =>
    simp only [Draw.expect]
    exact_mod_cast carry_eq r x
  | coin _ _ hl hr =>
    simp only [Draw.expect]
    linarith only [hl,hr]

/-- The expected carry is determined by translation invariance of the
uniform mask. No enumeration of the ring is required. -/
theorem uniform_carry (x : BitVec w) :
    (uniform w).expect (fun r => (carry r x : Rat)) = (x.toNat : Rat) / 2^w := by
  have h := balance (uniform w) x
  rw [uniform_add x (fun r => (r.toNat : Rat)), add_right_inj] at h
  rw [eq_div_iff (by positivity : (2 : Rat)^w ≠ 0), mul_comm]
  exact h

def skipFailure (q : Shares w) (k : Tape w) : Rat :=
  if total (skipComparison q k.1 k.2) = theta q then 0 else 1

/-- Exact failure probability of the no-comparison variant under the
same fresh preprocessing, conditional on any fixed pair of input shares. -/
theorem skip_probability (q : Shares w) :
    (coins w).expect (skipFailure q) = ((total q).toNat : Rat) / 2^w := by
  have fail (k : Tape w) : skipFailure q k = (carry (total k.1) (total q) : Rat) := by
    unfold skipFailure carry
    have h := skip_correct_iff q k.1 k.2
    unfold post at h
    split <;> split <;> simp_all
    omega
  simp only [coins, Draw.expect_bind, Draw.expect, fail, Draw.expect_const]
  refine Eq.trans ?_ ((uniform w).expect_const (((total q).toNat : Rat) / 2^w))
  apply Draw.congr
  intro a
  rw [← uniform_carry (total q), ← uniform_add a (fun r => (carry r (total q) : Rat))]
  apply Draw.congr
  intro b
  simp only [total, BitVec.add_comm a b]

end CrypTen.Wrap
