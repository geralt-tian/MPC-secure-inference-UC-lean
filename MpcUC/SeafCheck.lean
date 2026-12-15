import Std

/-!
Arithmetic and joint simulation for the two flags.
SEAF (USENIX Security 2025), Theorem 1 and Algorithm 2, pp. 3423–3424.
We model two *ideal* calls. No assertion about an OT implementation is made.
-/

set_option autoImplicit false

namespace Study.SEAF

/-- A local word m·H + y, with H = 2^(ℓ-1) in the paper. -/
structure Word where
  m : Bool
  y : Nat

def val (H : Nat) (a : Word) : Nat := (if a.m then H else 0) + a.y

def carry (H : Nat) (a b : Word) : Bool := decide (H - 1 - a.y < b.y)
def equal (H : Nat) (a b : Word) : Bool := decide (H - 1 - a.y = b.y)

abbrev Bits := Bool × Bool

/-- Reconstructed bits computed by the gate, before interpreting their meaning. -/
def flags (H : Nat) (a b : Word) : Bits :=
  (true ^^ a.m ^^ b.m ^^ carry H a b, equal H a b && (a.m ^^ b.m))

/-- DReLU and the test for the all-ones word. -/
def expected (H : Nat) (a b : Word) : Bits :=
  let x := (val H a + val H b) % (2 * H)
  (decide (x < H), decide (x = 2 * H - 1))

private theorem reduceOnce {s k : Nat} (hs : s < 2 * k) :
    s % k = if s < k then s else s - k := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Uniform in the word size, including both boundary residues. -/
theorem flags_correct (H : Nat) (a b : Word) (ha : a.y < H) (hb : b.y < H) :
    flags H a b = expected H a b := by
  have hs : val H a + val H b < 2 * (2 * H) := by
    unfold val
    split <;> split <;> omega
  unfold expected
  rw [reduceOnce hs]
  obtain ⟨ma, ya⟩ := a
  obtain ⟨mb, yb⟩ := b
  cases ma <;> cases mb <;>
    simp [flags, carry, equal, val] at * <;>
    split <;> try omega
  all_goals
    constructor
    · apply Bool.eq_iff_iff.mpr
      simp
      omega
    · omega

/-- false denotes party 0, true denotes party 1. -/
def atParty {α : Type} (p : Bool) (x : α × α) : α := if p then x.2 else x.1

/-- XOR-share a bit using party 0's mask. -/
def share (x mask : Bool) : Bits := (mask, x ^^ mask)

abbrev Tape := Bool × Bool × Bool
abbrev Outputs := Bits × Bits

/-- A complete record at the ideal-call boundary, including both local replies.
The input to AND is (eqShare, input.m). The AND reply is out.2. -/
structure View where
  input : Word
  cmpArg : Nat
  carryShare : Bool
  eqShare : Bool
  andArgs : Bits
  out : Bits

def cmpArg (H : Nat) (p : Bool) (a : Word) : Nat :=
  if p then a.y else H - 1 - a.y

/-- The three bits are independent uniform masks for carry, equality, and AND. -/
def real (H : Nat) (a b : Word) (p : Bool) (r : Tape) : Outputs × View :=
  let c := share (carry H a b) r.1
  let e := share (equal H a b) r.2.1
  let t := share ((e.1 ^^ e.2) && (a.m ^^ b.m)) r.2.2
  let outs := ((true ^^ a.m ^^ c.1, t.1), (b.m ^^ c.2, t.2))
  let w := atParty p (a, b)
  (outs, ⟨w, cmpArg H p w, atParty p c, atParty p e,
          (atParty p e, w.m), atParty p outs⟩)

/-- Only public data, the observed party's own input and output, and one fair bit. -/
def sim (H : Nat) (p : Bool) (w : Word) (out : Bits) (coin : Bool) : View :=
  ⟨w, cmpArg H p w, out.1 ^^ w.m ^^ (!p), coin, (coin, w.m), out⟩

/-- The ideal functionality samples two independent masks for the output bits. -/
def ideal (H : Nat) (a b : Word) (p : Bool) (r : Tape) : Outputs × View :=
  let f := expected H a b
  let outs := ((r.1, r.2.2), (f.1 ^^ r.1, f.2 ^^ r.2.2))
  (outs, sim H p (atParty p (a, b)) (atParty p outs) r.2.1)

def tapes : List Tape :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

theorem tapes_uniform : tapes.Nodup ∧ ∀ r : Tape, r ∈ tapes := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, j, k⟩
  cases i <;> cases j <;> cases k <;> decide

private def flip (u v : Bool) (r : Tape) : Tape := (u ^^ r.1, v ^^ r.2.1, r.2.2)

private theorem flip_perm : ∀ u v : Bool, (tapes.map (flip u v)).Perm tapes := by decide

/-- An equality up to reordering of the 8 equally likely observations, jointly
with BOTH outputs. The permutation may use secrets. The simulator never does. -/
theorem joint_simulation (H : Nat) (a b : Word) (p : Bool) (ha : a.y < H) (hb : b.y < H) :
    (tapes.map (real H a b p)).Perm (tapes.map (ideal H a b p)) := by
  let π := flip (true ^^ a.m) (p && equal H a b)
  have h : real H a b p = ideal H a b p ∘ π := by
    funext r
    simp only [Function.comp_apply, ideal, ← flags_correct H a b ha hb]
    simp only [real, flags, share, atParty, sim, π, flip]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      generalize carry H a b = c, equal H a b = e, a.m = m₀, b.m = m₁, r.1 = i, r.2.1 = j
      cases c <;> cases e <;> cases m₀ <;> cases m₁ <;> cases i <;> cases j <;> rfl
  rw [h, ← List.map_map]
  exact (flip_perm _ _).map _

/-- Every observation test has equal probability. Both denominators are 8. -/
theorem event_counts (H : Nat) (a b : Word) (p : Bool) (ha : a.y < H) (hb : b.y < H)
    (test : Outputs × View → Bool) :
    tapes.countP (test ∘ real H a b p) = tapes.countP (test ∘ ideal H a b p) := by
  simpa only [List.countP_map] using (joint_simulation H a b p ha hb).countP_eq test

/-- The actual pair of outputs XORs to the two specified flags for every tape. -/
theorem reconstruct (H : Nat) (a b : Word) (p : Bool) (r : Tape)
    (ha : a.y < H) (hb : b.y < H) :
    let o := (real H a b p r).1
    (o.1.1 ^^ o.2.1, o.1.2 ^^ o.2.2) = expected H a b := by
  rw [← flags_correct H a b ha hb]
  simp only [real, share, flags]
  generalize carry H a b = c, equal H a b = e, a.m = m, b.m = n, r.1 = i, r.2.1 = j, r.2.2 = k
  cases c <;> cases e <;> cases m <;> cases n <;> cases i <;> cases j <;> cases k <;> rfl
end Study.SEAF
