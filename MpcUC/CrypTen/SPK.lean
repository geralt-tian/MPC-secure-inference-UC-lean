import Std

/-!
# CrypTen's 64-bit set / propagate / kill adder

The reconstructed circuit uses six parallel prefix rounds. Its public
multipliers act on each XOR share separately, so we also prove that
multiplication on the masked wires preserves XOR. This is a word-level
correctness result. Private bitwise AND is assumed to reconstruct AND.
-/
set_option autoImplicit false
namespace CrypTen.SPK

abbrev Word := BitVec 64
abbrev State := Word × Word

/-- Source positions of arrows in the six levels of the prefix network. -/
def mask (d : Fin 6) : Word :=
  match d.val with
  | 0 => 6148914691236517205
  | 1 => 2459565876494606882
  | 2 => 578721382704613384
  | 3 => 36029346783166592
  | 4 => 140737488388096
  | _ => 2147483648

def multiplier (d : Fin 6) : Word := (1 <<< (2^d.val + 1 : Nat)) - 2
def targets (d : Fin 6) : Word := mask d * multiplier d

def fan (d : Fin 6) (x : Word) : Word := (x &&& mask d) * multiplier d

def step (d : Fin 6) (sp : State) : State :=
  let p₀ := sp.2 &&& targets d
  (sp.1 ^^^ (p₀ &&& fan d sp.1),
   (sp.2 &&& ~~~(targets d)) ^^^ (p₀ &&& fan d sp.2))

def tree (sp : State) : State :=
  step 5 (step 4 (step 3 (step 2 (step 1 (step 0 sp)))))

def add (x y : Word) : Word :=
  let p := x ^^^ y
  p ^^^ ((tree (x &&& y, p)).1 <<< 1)

/-! ## Public fan-out

Expand each constant multiplier as a sequence of doublings. A finite check
on the public masks establishes disjointness at each doubling. This makes
the multiplication a collection of copies of individual input bits.
-/

private def coeff : Nat → Word
  | 0 => 2
  | k+1 => coeff k + (coeff k <<< (2^k : Nat))

private def disjoint (m : Word) : Nat → Bool
  | 0 => true
  | k+1 =>
    let a := m * coeff k
    disjoint m k && ((a &&& (a <<< (2^k : Nat))) == 0#64)

private def source (m : Word) : Nat → Nat → Nat
  | 0, i => i-1
  | k+1, i =>
    if (m * coeff k).getLsbD i then source m k i
    else source m k (i - 2^k)

private theorem duplicate (x : Word) (k : Nat) :
    x * coeff (k+1) = x * coeff k + ((x * coeff k) <<< (2^k : Nat)) := by
  rw [coeff, BitVec.mul_add, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]

private theorem spread (m x : Word) (k : Nat) (h : disjoint m k = true)
    (i : Nat) (hi : i < 64) :
    ((x &&& m) * coeff k).getLsbD i =
      ((m * coeff k).getLsbD i && x.getLsbD (source m k i)) := by
  induction k generalizing i with
  | zero =>
    change ((x &&& m) * BitVec.twoPow 64 1).getLsbD i =
      ((m * BitVec.twoPow 64 1).getLsbD i && x.getLsbD (i-1))
    simp only [BitVec.mul_twoPow_eq_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    ac_rfl
  | succ k ih =>
    simp only [disjoint, Bool.and_eq_true, beq_iff_eq] at h
    have gap (j : Nat) := congrArg (fun v : Word => v.getLsbD j) h.2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at gap
    have clear : ((x &&& m) * coeff k &&& (((x &&& m) * coeff k) <<< (2^k : Nat))) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
        ih h.1 _ hj, ih h.1 _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj)]
      have g := gap j
      grind
    rw [duplicate, duplicate m, BitVec.add_eq_or_of_and_eq_zero _ _ clear,
      BitVec.add_eq_or_of_and_eq_zero _ _ h.2]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, ih h.1 _ hi,
      ih h.1 _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi), source]
    have g := gap i
    split
    · rename_i on
      simp only [on, Bool.true_and] at g
      simp [on, show (decide (i < 64) && !decide (i < 2^k) &&
          ((m * coeff k).getLsbD (i - 2^k) && x.getLsbD (source m k (i - 2^k)))) = false from
        by rw [← Bool.and_assoc, g]; rfl]
    · rename_i off
      simp [off, Bool.and_assoc]

private theorem checkMask :
    ∀ d : Fin 6, multiplier d = coeff d.val ∧ disjoint (mask d) d.val = true := by
  decide +kernel

private theorem fan_bit (d : Fin 6) (x : Word) (i : Nat) (hi : i < 64) :
    (fan d x).getLsbD i =
      ((targets d).getLsbD i && x.getLsbD (source (mask d) d.val i)) := by
  unfold fan targets
  rw [(checkMask d).1]
  exact spread _ _ _ (checkMask d).2 i hi

/-- The masked fan-out multiplication can run on local XOR shares. -/
theorem fan_xor (d : Fin 6) (x y : Word) :
    fan d (x ^^^ y) = fan d x ^^^ fan d y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, fan_bit d _ i hi, fan_bit d _ i hi, fan_bit d _ i hi,
    BitVec.getLsbD_xor, Bool.and_xor_distrib_left]

/-! ## Prefix invariant

In each block of width 2^k the pair (Sᵢ,Pᵢ) maps the carry entering the
block to the carry leaving bit i. A target joins a higher block to the
completed lower block. Non-targets keep their previous block boundary.
Only the public wiring is checked by finite evaluation.
-/
private def lower (k i : Nat) := i / (2^k) * (2^k)

private theorem wiring : ∀ d : Fin 6, ∀ i : Fin 64,
    if (targets d).getLsbD i.val then
      let j := source (mask d) d.val i.val
      j < 64 ∧ lower d.val i.val = j+1 ∧ lower (d.val+1) i.val = lower d.val j
    else lower (d.val+1) i.val = lower d.val i.val := by
  decide +kernel

private def Valid (x y : Word) (k : Nat) (sp : State) : Prop :=
  ∀ i : Nat, i < 64 →
    (sp.1.getLsbD i ^^ (sp.2.getLsbD i && BitVec.carry (lower k i) x y false)) =
      BitVec.carry (i+1) x y false

private theorem start (x y : Word) : Valid x y 0 (x &&& y, x ^^^ y) := by
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, lower, Nat.pow_zero, Nat.div_one,
    Nat.mul_one, BitVec.carry_succ]
  exact (by decide +kernel :
    ∀ a b c : Bool, ((a && b) ^^ ((a ^^ b) && c)) = a.atLeastTwo b c) _ _ _

private theorem extend {x y : Word} (d : Fin 6) {sp : State} (h : Valid x y d.val sp) :
    Valid x y (d.val+1) (step d sp) := by
  intro i hi
  have arrows := wiring d ⟨i, hi⟩
  change (if (targets d).getLsbD i then _ else _) at arrows
  simp only [step, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, fan_bit d _ i hi]
  split at arrows
  · rename_i active
    obtain ⟨hj, enter, boundary⟩ := arrows
    have edge := h i hi
    rw [enter, ← h _ hj] at edge
    simp only [active, Bool.true_and, Bool.and_true, Bool.not_true, Bool.and_false,
      Bool.false_xor, boundary, Bool.and_xor_distrib_left, ← Bool.and_assoc, ← Bool.xor_assoc] at *
    exact edge
  · rename_i inactive
    simp [inactive, arrows, h i hi]

private theorem complete (x y : Word) : Valid x y 6 (tree (x &&& y, x ^^^ y)) :=
  extend 5 (extend 4 (extend 3 (extend 2 (extend 1 (extend 0 (start x y))))))

/-- Equality of all 64 result bits, including modular overflow. -/
theorem add_eq (x y : Word) : add x y = x + y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [add, BitVec.getLsbD_add hi, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and, Bool.xor_assoc]
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < 64 := Nat.lt_of_succ_lt hi
    have edge := complete x y j hj
    have first : lower 6 j = 0 := by
      unfold lower
      rw [Nat.div_eq_of_lt (show j < 2^6 from hj), Nat.zero_mul]
    simp [first] at edge
    simp [edge]

end CrypTen.SPK
