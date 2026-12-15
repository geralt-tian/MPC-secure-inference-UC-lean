import MpcUC.GeoDivArithmetic

/-!
GEO Algorithm 3, deterministic execution given all five independent masks.
MW, the two table lookups, DReLU and B2A are ideal subcalls. The tables
are computed locally. Each subcall reconstructs its own arguments inside
the ideal functionality and returns only shares.
-/
set_option autoImplicit false
namespace Study.GEO.Division

variable {w k n : Nat}

/-- Public parameters and exactly one party's input share. -/
structure Input where
  H : Int
  B : Int
  d : Int
  x : Int

def localInput (p : Bool) (q : Request w k) : Input :=
  ⟨q.H, q.B, q.d, atParty p (q.a, q.b)⟩

/-- Entries j = 0, 1, 2. Both tables use the same index, with different widths. -/
structure Tables (w k : Nat) where
  quotient : Fin 3 → BitVec (w+1)
  residue : Fin 3 → BitVec (k+1)

def tables (w k : Nat) (p : Bool) (i : Input) : Tables w k :=
  let t := fun j : Fin 3 => row i.H i.x j.val
  if p then
    ⟨fun j => BitVec.ofInt _ (t j / i.d), fun j => BitVec.ofInt _ (t j % i.d)⟩
  else ⟨fun _ => 0, fun _ => 0⟩

def share (x r : BitVec n) : BitVec n × BitVec n := (r, x - r)

@[simp] theorem share_sum (x r : BitVec n) : (share x r).1 + (share x r).2 = x := by
  change r + (x - r) = x
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

def fMW (q : Request w k) (r : BitVec 2) :=
  share (BitVec.ofInt 2 (mw q.H q.a q.b)) r

/-- The unused index 3 is totalized to zero. The proof below shows it
cannot occur for indices from the MW call. -/
def fLUT (a b : Fin 3 → BitVec n) (index : BitVec 2 × BitVec 2) (r : BitVec n) :=
  let j := (index.1 + index.2).toNat
  let x := if h : j < 3 then a ⟨j, h⟩ + b ⟨j, h⟩ else 0
  share x r

def fDReLU (x : BitVec n × BitVec n) (r : Bool) :=
  (r, decide (0 ≤ (x.1 + x.2).toInt) ^^ r)

def fB2A (bits : Bool × Bool) (r : BitVec n) :=
  share (BitVec.ofInt n (if bits.1 ^^ bits.2 then 1 else 0)) r

/-- One party's four replies up to and including the carry bit.
This type is also used for the four independent masks of those calls. -/
structure Replies (w k : Nat) where
  index : BitVec 2
  quotient : BitVec (w+1)
  residue : BitVec (k+1)
  carry : Bool

def temp (p : Bool) (i : Input) (r : BitVec (k+1)) : BitVec (k+1) :=
  if p then r else BitVec.ofInt _ (i.x % i.d - i.d) + r

def partialQuot (p : Bool) (i : Input) (x : BitVec (w+1)) : BitVec (w+1) :=
  if p then x else BitVec.ofInt _ (i.x / i.d) + x

/-- Lines 6–10. Neither party learns the other party's table or replies. -/
def calls (q : Request w k) (r : Replies w k) : Replies w k × Replies w k :=
  let i₀ := localInput false q
  let i₁ := localInput true q
  let t₀ := tables w k false i₀
  let t₁ := tables w k true i₁
  let idx := fMW q r.index
  let x := fLUT t₀.quotient t₁.quotient idx r.quotient
  let y := fLUT t₀.residue t₁.residue idx r.residue
  let c := fDReLU (temp false i₀ y.1, temp true i₁ y.2) r.carry
  (⟨idx.1, x.1, y.1, c.1⟩, ⟨idx.2, x.2, y.2, c.2⟩)

/-- Exact secrets of the first four calls, used only in the proof. -/
def secrets (q : Request w k) : Replies w k :=
  ⟨BitVec.ofInt 2 (mw q.H q.a q.b), BitVec.ofInt _ (numerator q / q.d),
   BitVec.ofInt _ (numerator q % q.d), decide (0 ≤ tempInt q)⟩

def other (s r : Replies w k) : Replies w k :=
  ⟨s.index - r.index, s.quotient - r.quotient, s.residue - r.residue, s.carry ^^ r.carry⟩

private theorem lookup (q : Request w k) (r : Replies w k) :
    let a := tables w k false (localInput false q)
    let b := tables w k true (localInput true q)
    let idx := fMW q r.index
    fLUT a.quotient b.quotient idx r.quotient =
      share (secrets q).quotient r.quotient ∧
    fLUT a.residue b.residue idx r.residue = share (secrets q).residue r.residue := by
  have zero {m : Nat} (x : BitVec m) : 0 + x = x := BitVec.zero_add x
  obtain ⟨hi, hj⟩ := mw_index q
  simp only [fLUT, fMW, share_sum, dite_eq_left hj, tables, localInput, atParty,
    Bool.false_eq_true, ↓reduceIte, hi, secrets, numerator, zero, and_self]

private theorem carry_exact (q : Request w k) (r : Replies w k) :
    let y := share (secrets q).residue r.residue
    fDReLU (temp false (localInput false q) y.1, temp true (localInput true q) y.2)
      r.carry = (r.carry, (secrets q).carry ^^ r.carry) := by
  have h : q.a % q.d - q.d + numerator q % q.d = tempInt q := by
    unfold tempInt
    omega
  simp only [fDReLU, temp, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc, share_sum,
    localInput, atParty, secrets, ← BitVec.ofInt_add, h, temp_exact]

/-- All four calls return complementary shares of their intended secrets. -/
theorem calls_eq (q : Request w k) (r : Replies w k) :
    calls q r = (r, other (secrets q) r) := by
  obtain ⟨hx, hy⟩ := lookup q r
  unfold calls
  dsimp only
  rw [hx, hy, carry_exact]
  rfl

def base (q : Request w k) (r : Replies w k) : BitVec (w+1) :=
  partialQuot false (localInput false q) r.quotient

/-- Lines 11–12. Keep the B2A shares as well as the final outputs for the view. -/
def finish (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    Outputs w × Outputs w :=
  let t := calls q r
  let z := fB2A (t.1.carry, t.2.carry) m
  let x₀ := partialQuot false (localInput false q) t.1.quotient
  let x₁ := partialQuot true (localInput true q) t.2.quotient
  ((x₀ + z.1, x₁ + z.2), z)

private theorem b2a_exact (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    fB2A ((calls q r).1.carry, (calls q r).2.carry) m =
      share (BitVec.ofInt _ (correction q)) m := by
  have xor (a b : Bool) : (a ^^ (b ^^ a)) = b := by cases a <;> cases b <;> rfl
  simp only [calls_eq, other, fB2A, xor, secrets, decide_eq_true_eq, correction]

private theorem shuffle (a b c d : BitVec n) : a + b + (c + d) = a + c + (b + d) := by
  rw [BitVec.add_assoc, ← BitVec.add_assoc b c, BitVec.add_comm b c,
    BitVec.add_assoc c b, ← BitVec.add_assoc]

theorem reconstruct (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    let o := (finish q r m).1
    o.1 + o.2 = target q := by
  simp only [finish, b2a_exact]
  simp only [calls_eq, partialQuot, localInput, atParty,
    Bool.false_eq_true, ↓reduceIte]
  rw [shuffle, share_sum, BitVec.add_assoc _ r.quotient]
  simp only [other, secrets, target, division, BitVec.ofInt_add]
  rw [BitVec.add_comm r.quotient, BitVec.sub_add_cancel]

theorem correct_tape (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    post q (finish q r m).1 := by
  unfold post
  rw [reconstruct, target_exact]

end Study.GEO.Division
