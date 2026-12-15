import MpcUC.GeoCheck

/-!
GEO Theorem 1 in a two-call hybrid. The first call XOR-shares the exact
integer predicate M*. The second converts that shared bit to arithmetic
shares modulo 4. This does not model a particular comparator or OT backend.
-/

set_option autoImplicit false

namespace Study.GEO

abbrev Tape := Bool × BitVec 2
abbrev Outputs := BitVec 2 × BitVec 2

/-- false observes P₀ and true observes P₁. -/
def atParty {α : Type} (p : Bool) (x : α × α) : α := if p then x.2 else x.1

structure View where
  input : Int
  cmpArg : Int
  cmpShare : Bool
  b2aArg : Bool
  b2aReply : BitVec 2
  out : BitVec 2

def cmpArg (H B : Int) (p : Bool) (w : Int) : Int :=
  if p then w else (w - B) % (2 * H)

def mStar (H B a b : Int) : Bool :=
  decide (cmpArg H B false a + cmpArg H B true b ≥ 2 * (2 * H) - 2 * B)

def delta (B a : Int) : BitVec 2 := if a ≥ B then 1 else 0

private def encode (v : Bool) : BitVec 2 := if v then 1 else 0

/-- Ideal Boolean-to-arithmetic conversion of the XOR of both inputs. -/
def b2a (c : Bool × Bool) (mask : BitVec 2) : Outputs :=
  (mask, encode (c.1 ^^ c.2) - mask)

/-- Each call uses an independent uniform mask. P₀ adds its local correction. -/
def real (H B a b : Int) (p : Bool) (r : Tape) : Outputs × View :=
  let c := (r.1, mStar H B a b ^^ r.1)
  let t := b2a c r.2
  let outs := (t.1 + delta B a, t.2)
  let w := atParty p (a, b)
  (outs, ⟨w, cmpArg H B p w, atParty p c, atParty p c, atParty p t, atParty p outs⟩)

/-- The observer's local input, local output, public parameters and one fresh bit. -/
def sim (H B : Int) (p : Bool) (w : Int) (out : BitVec 2) (coin : Bool) : View :=
  ⟨w, cmpArg H B p w, coin, coin, if p then out else out - delta B w, out⟩

/-- Appendix C's MW on the ordered pair of shares, split using a uniform mask. -/
def ideal (H B a b : Int) (p : Bool) (r : Tape) : Outputs × View :=
  let outs := (r.2, BitVec.ofInt 2 (mw H a b) - r.2)
  (outs, sim H B p (atParty p (a, b)) (atParty p outs) r.1)

def tapes : List Tape :=
  [(false, 0), (false, 1), (false, 2), (false, 3),
   (true, 0), (true, 1), (true, 2), (true, 3)]

theorem tapes_uniform : tapes.Nodup ∧ ∀ r : Tape, r ∈ tapes := by
  refine ⟨by decide, ?_⟩
  rintro ⟨i, j⟩
  exact (show ∀ v : Bool, ∀ x : BitVec 2, (v, x) ∈ tapes by decide) i j

private def rekey (u : Bool) (d : BitVec 2) (r : Tape) : Tape :=
  (u ^^ r.1, r.2 + d)

private theorem rekey_perm : ∀ (u : Bool) (d : BitVec 2),
    (tapes.map (rekey u d)).Perm tapes := by decide

private theorem unmask (v i : Bool) : (i ^^ (v ^^ i)) = v := by
  cases v <;> cases i <;> rfl

private theorem cancel : ∀ x y d : BitVec 2, (x + d) - (y + d) = x - y := by decide

private theorem encoded {H B a b : Int} (hB : 0 < B ∧ B ≤ H)
    (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H)
    (hx : -B ≤ signed H a b ∧ signed H a b < B) :
    BitVec.ofInt 2 (mw H a b) = encode (mStar H B a b) + delta B a := by
  rw [theorem1 hB ha hb hx]
  simp only [mStar, cmpArg, encode, delta, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> split <;> rfl

/-- Four residues suffice, so the reconstructed unsigned integer is exactly MW. -/
theorem reconstruct (H B a b : Int) (p : Bool) (r : Tape) (hB : 0 < B ∧ B ≤ H)
    (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H)
    (hx : -B ≤ signed H a b ∧ signed H a b < B) :
    let o := (real H B a b p r).1
    ((o.1 + o.2).toNat : Int) = mw H a b := by
  have exactShare (x : BitVec 2) :
      ((x + (BitVec.ofInt 2 (mw H a b) - x)).toNat : Int) = mw H a b := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
    unfold mw
    split <;> split <;> rfl
  have h := exactShare (r.2 + delta B a)
  rw [encoded hB ha hb hx, cancel] at h
  simpa only [real, b2a, unmask] using h

/-- Equality of the joint law of both outputs and the observed party's call log.
The coupling may depend on M*, while the simulator only uses local data. -/
theorem joint_simulation (H B a b : Int) (p : Bool) (hB : 0 < B ∧ B ≤ H)
    (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H)
    (hx : -B ≤ signed H a b ∧ signed H a b < B) :
    (tapes.map (real H B a b p)).Perm (tapes.map (ideal H B a b p)) := by
  let π := rekey (p && mStar H B a b) (delta B a)
  have paired : real H B a b p = ideal H B a b p ∘ π := by
    funext r
    simp only [Function.comp_apply, real, ideal, sim, π, rekey, b2a,
      encoded hB ha hb hx, cancel, atParty]
    cases p <;> simp [BitVec.add_sub_cancel, unmask]
  rw [paired, ← List.map_map]
  exact (rekey_perm _ _).map _

/-- Any test of the joint observation has equal counts out of eight. -/
theorem event_counts (H B a b : Int) (p : Bool) (hB : 0 < B ∧ B ≤ H)
    (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H)
    (hx : -B ≤ signed H a b ∧ signed H a b < B)
    (test : Outputs × View → Bool) :
    tapes.countP (test ∘ real H B a b p) = tapes.countP (test ∘ ideal H B a b p) := by
  simpa only [List.countP_map] using (joint_simulation H B a b p hB ha hb hx).countP_eq test

end Study.GEO
