import MpcUC.Registry

/-!
GEO §4.1–4.2, Algorithm 1. Public L = 2H and A = L − 2B.
The wide branch uses L−1−u < v to avoid an out-of-range sentinel.
For A > 0 both integer quotients, including K itself, must fit.
The small-B sum is checked separately from the comparison-based port.
-/
set_option autoImplicit false
namespace Study.GEO.Compare
open PortUC

def modulus (H : Int) := (2 * H).toNat
def gapSize (H B : Int) := (2 * H - 2 * B).toNat
def u (q : Request) := (cmpArg q.H q.B false q.a).toNat

/-- The promised signed interval excludes the gap, including at signed = -B. -/
theorem bounds (q : Request) :
    let L := modulus q.H
    let A := gapSize q.H q.B
    u q < L ∧ q.b.toNat < L ∧
    (u q + q.b.toNat < L ∨ L + A ≤ u q + q.b.toNat) ∧
    (mStar q.H q.B q.a q.b = true ↔ L + A ≤ u q + q.b.toNat) := by
  obtain ⟨H, B, a, b, hB, ha, hb, hx⟩ := q
  have sum : (a + b) % (2 * H) = if a + b ≥ 2 * H then a + b - 2 * H else a + b := by
    split
    · rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have shift : (a - B) % (2 * H) = if a ≥ B then a - B else a - B + 2 * H := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only [signed] at hx
  simp only [u, mStar, cmpArg, modulus, gapSize, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  omega

/-- Lemma 1, using a weak inequality in the low branch also permits equality. -/
theorem quotient_order {A x y : Nat} (ha : 0 < A) (h : x ≤ y ∨ y + A ≤ x) :
    y / A < x / A ↔ y < x := by
  rcases h with low | high
  · have : x / A ≤ y / A := Nat.div_le_div_right low
    omega
  · have h' : (y + A) / A ≤ x / A := Nat.div_le_div_right high
    rw [Nat.add_div_right _ ha] at h'
    omega

/-- Lemma 2 for the shifted inputs. -/
theorem compressed_compare {L A x v : Nat} (ha : 0 < A) (hu : x < L)
    (hgap : x + v < L ∨ L + A ≤ x + v) :
    (L - x) / A < v / A ↔ L + A ≤ x + v := by
  rw [quotient_order ha (by omega)]
  omega

/-- Full width needs no representation of L. When L=2^ℓ this uses ℓ bits. -/
def width (L A : Nat) : Nat :=
  if A = 0 then (L - 1).log2 + 1 else (L / A).log2 + 1

def operand (L A : Nat) (p : Bool) (w : Nat) : Nat :=
  if A = 0 then (if p then w else L - 1 - w)
  else if p then w / A else (L - w) / A

theorem inputs_fit {L A x v : Nat} (hv : v < L) :
    operand L A false x < 2 ^ width L A ∧ operand L A true v < 2 ^ width L A := by
  simp only [operand, width, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self,
      Nat.lt_of_le_of_lt (by omega) Nat.lt_log2_self⟩
  · exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le _ _)) Nat.lt_log2_self,
      Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt hv)) Nat.lt_log2_self⟩

def word (L A : Nat) (p : Bool) (w : Nat) : BitVec (width L A) :=
  BitVec.ofNat (width L A) (operand L A p w)

/-- One ideal unsigned comparison on the locally encoded words. -/
def compareWords (L A x v : Nat) : Bool :=
  decide (word L A false x < word L A true v)

theorem words_correct {L A x v : Nat} (hu : x < L) (hv : v < L)
    (hg : x + v < L ∨ L + A ≤ x + v) :
    compareWords L A x v = true ↔ L + A ≤ x + v := by
  obtain ⟨l, r⟩ := inputs_fit (x := x) (A := A) hv
  rw [compareWords, decide_eq_true_eq]
  change (word L A false x).toNat < (word L A true v).toNat ↔ _
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r]
  by_cases h : A = 0
  · simp only [operand, h, ↓reduceIte, Bool.false_eq_true]
    omega
  · simpa only [operand, h, ↓reduceIte, Bool.false_eq_true] using
      compressed_compare (by omega : 0 < A) hu hg

/-- Lines 14–18 after reconstruction, counting the terms i < K. -/
def bitMulSum (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bitMulSum x y k + if x = k ∧ k < y then 1 else 0

theorem bitMulSum_eq (x y k : Nat) :
    bitMulSum x y k = if x < k ∧ x < y then 1 else 0 := by
  induction k with
  | zero => simp [bitMulSum]
  | succ k ih => rw [bitMulSum, ih]; split <;> split <;> split <;> omega

/-- The sum is binary. If y ≤ K, the comparison can only succeed with x < K. -/
theorem bitMul_correct {L A x v : Nat} (ha : 0 < A) (hu : x < L) (hv : v < L)
    (hg : x + v < L ∨ L + A ≤ x + v) :
    bitMulSum ((L - x) / A) (v / A) (L / A) = if L + A ≤ x + v then 1 else 0 := by
  have h : v / A ≤ L / A := Nat.div_le_div_right (Nat.le_of_lt hv)
  have h' := compressed_compare ha hu hg
  rw [bitMulSum_eq]
  split <;> split <;> omega

def comparison (q : Request) : Bool :=
  compareWords (modulus q.H) (gapSize q.H q.B) (u q) q.b.toNat

theorem comparison_correct (q : Request) : comparison q = mStar q.H q.B q.a q.b := by
  obtain ⟨hu, hv, hg, hm⟩ := bounds q
  exact Bool.eq_iff_iff.mpr ((words_correct hu hv hg).trans hm.symm)

/-- Branch at 8B < 3L using exact integer arithmetic. No division by zero
is needed on the full-width path. The return value is the reconstructed MW. -/
def algorithm1 (q : Request) : Int :=
  let L := modulus q.H
  let A := gapSize q.H q.B
  let bit := if 8 * q.B < 3 * (2 * q.H)
    then bitMulSum ((L - u q) / A) (q.b.toNat / A) (L / A)
    else if comparison q then 1 else 0
  (bit : Int) + (if q.a ≥ q.B then 1 else 0)

theorem algorithm1_correct (q : Request) : algorithm1 q = mw q.H q.a q.b := by
  obtain ⟨hu, hv, hg, hm⟩ := bounds q
  rw [theorem1 q.hB q.ha q.hb q.hx]
  have hh : mStar q.H q.B q.a q.b = true ↔
      (q.a - q.B) % (2 * q.H) + q.b ≥ 2 * (2 * q.H) - 2 * q.B := by
    simp [mStar, cmpArg]
  simp only [← hh]
  simp only [algorithm1, comparison_correct, hm]
  split
  · have ha : 0 < gapSize q.H q.B := by unfold gapSize; have := q.hB; omega
    rw [bitMul_correct ha hu hv hg]
    split <;> rfl
  · split <;> rfl

/-- Literal lines 5–6 over integers use a complement. The equivalent direct
predicate used by the port has two operands strictly below L. -/
theorem full_equiv {L x v : Nat} (hx : x < L) (hv : v < L) :
    (¬ x < L - v) ↔ L - 1 - x < v := by omega

/-- L=16, B=8, x₀=x₁=0. Reducing the sentinel to four bits flips the answer. -/
theorem sentinel_witness :
    mw 8 0 0 = 0 ∧ (8 : Nat) < 16 ∧ ¬ (BitVec.ofNat 4 8 < BitVec.ofNat 4 16) := by
  decide

/-- L=16, B=6, so K=4. Two low bits cannot encode the left quotient K. -/
theorem width_witness :
    (-6 ≤ signed 8 6 5 ∧ signed 8 6 5 < 6) ∧ mw 8 6 5 = 1 ∧
    (let x := (6 + 16 - 6) % 16
     let i := (16 - x) / (16 - 2 * 6)
     let j := 5 / (16 - 2 * 6)
     i = 4 ∧ j = 1 ∧ ¬ i < j ∧ (BitVec.ofNat 2 i < BitVec.ofNat 2 j) ∧
     width 16 4 = 3 ∧ compareWords 16 4 x 5 = false) := by
  decide

/-- The local call log includes the width and the actual unsigned word. -/
structure View where
  localData : Early
  size : Nat
  arg : BitVec size

def logEntry (p : Bool) (e : Early) : View :=
  let L := modulus e.H
  let A := gapSize e.H e.B
  ⟨e, width L A, word L A p e.cmpArg.toNat⟩

private def coin : Draw Bool := .coin (.pure false) (.pure true)

/-- A comparison-based variant on the whole valid domain, using the same
quotient comparison also below 3L/8. The comparator itself is ideal. -/
def port (p : Bool) : Port Request (Bool × Bool) View Unit := fun q =>
  coin.bind fun r =>
    let bits := (r, comparison q ^^ r)
    let w := atParty p (q.a, q.b)
    let e : Early := ⟨q.H, q.B, w, cmpArg q.H q.B p w, atParty p bits⟩
    .pure (bits, logEntry p e, ())

def simulate (p : Bool) (e : Early) : Draw (View × Unit) :=
  .pure (logEntry p e, ())

theorem certified (p : Bool) : LocalLaw (port p) (F p) (simulate p) := by
  intro q f
  simp only [port, comparison_correct, F, Draw.expect_bind, Draw.expect, simulate]
  rfl

/-- Fixed-width ideal comparison followed by the one-ideal-OT B2A protocol.
This port does not simulate the distinct wire trace of the BitMul loop. -/
def service (p : Bool) := chain (port p) wire (OT.port p)

theorem accepted : Certified spec service :=
  ⟨fun p => replace_staged p (certified p) (OT.certified p)⟩

end Study.GEO.Compare
