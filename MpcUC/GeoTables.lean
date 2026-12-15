import MpcUC.FixedPoint
import MpcUC.GeoShift
import MpcUC.GeoRangeExp
import MpcUC.GeoIdentities

/-!
GEO Algorithms 4 and 6 on encoded tables. Coefficients are public functions
applied locally to the corresponding share. Exact truncation is a separate
hybrid. For the paper's local shifts the selected row has a carry term, and
we keep that term instead of transferring the exact variant's simulation.
-/
set_option autoImplicit false
namespace Study.GEO.Tables
open PortUC
open PortUC.Shared (Pair)

abbrev Triple (α : Type) := α × α × α
def rows {α : Type} (x : Fin 3 → α) : Triple α := (x 0, x 1, x 2)

def lookup {α : Type} (v : Triple α) (j : BitVec 2) :=
  if j = 0 then v.1 else if j = 1 then v.2.1 else v.2.2

variable {l f d μ n k w : Nat}

def coefficient (q : Pair (n+1)) : Int :=
  mw (2^n) q.1.toNat q.2.toNat

def slot (q : Pair (n+1)) : Fin 3 :=
  ⟨(coefficient q).toNat, by
    unfold coefficient
    rcases Identities.index (H:=2^n) (a:=q.1.toNat) (b:=q.2.toNat) with h|h|h <;> rw [h] <;> decide⟩

theorem selected {α : Type} (q : Pair (n+1)) (x : Fin 3 → α) :
    lookup (rows x) (BitVec.ofInt 2 (coefficient q)) = x (slot q) := by
  unfold slot coefficient
  rcases Identities.index (H:=2^n) (a:=q.1.toNat) (b:=q.2.toNat) with h|h|h <;> simp only [h]
  all_goals rfl

/-- Local shifts before a shared lookup. The masking word is per row. -/
def shifted (n k : Nat) (v mask : Fin 3 → BitVec w) (q : Pair (d+1)) : BitVec n :=
  lookup (rows (fun i => Shift.localWord n k (mask i) +
    Shift.localWord n k (v i - mask i))) (BitVec.ofInt 2 (coefficient q))

theorem shifted_exact (v mask : Fin 3 → BitVec w) (q : Pair (d+1)) (h : n + k ≤ w) :
    shifted n k v mask q =
      BitVec.ofInt n (Shift.floorValue k (v (slot q)) -
        Shift.carry k (mask (slot q)) (v (slot q) - mask (slot q))) := by
  unfold shifted
  rw [selected, Shift.exact_mod h, BitVec.add_comm (mask _), BitVec.sub_add_cancel]

/-- A final ideal gate with fresh output shares and no local addition. -/
def finish {R : Type} [Pads R] (replies : Pair n → R) (target : Pair n → BitVec l)
    (out : Pair n → BitVec l) (h : ∀ q, out q = target q) :
    Shared.Plan (Pair n) (BitVec n) R l where
  input p q := Shared.atSide p q.1 q.2
  values q := .pure (replies q, out q)
  offset _ := 0
  linear _ _ := by simp
  post q o := o.1 + o.2 = target q
  valid q := by
    intro m
    change m + ((out q + 0) - m) = target q
    rw [BitVec.add_comm m, BitVec.sub_add_cancel]
    simp [h]

namespace Exp

/-- μ+10-bit local factors and 34-bit correction encodings at precision 32. -/
structure Params (μ f d l : Nat) where
  localFactor : BitVec (f+3) → BitVec (μ+10)
  correction : Fin 3 → BitVec 34
  shiftFits : d ≤ 52
  outputFits : l ≤ 2*μ + 2 + d

variable (a : Params μ f d l)

abbrev Full (μ : Nat) := BitVec (2*(μ+10)+34)
abbrev Tape (μ l : Nat) := BitVec (2*(μ+10)) × Triple (Full μ) × Triple (BitVec l) × BitVec 2

def product (q : Pair (f+3)) : BitVec (2*(μ+10)) :=
  BitVec.ofInt _ ((a.localFactor q.1).toInt * (a.localFactor q.2).toInt)

def entry (q : Pair (f+3)) (i : Fin 3) : Full μ :=
  BitVec.ofInt _ ((product a q).toInt * (a.correction i).toInt)

def scaled (q : Pair (f+3)) (i : Fin 3) : BitVec l :=
  BitVec.ofInt l (Shift.floorValue (52-d) (entry a q i))

def target (q : Pair (f+3)) := scaled a q (slot q)

/-- The ideal lookup can operate on the already narrowed rows. -/
theorem narrow (q : Pair (f+3)) (i : Fin 3) :
    (BitVec.ofInt (2*μ+2+d) (Shift.floorValue (52-d) (entry a q i))).setWidth l =
      scaled a q i := FixedPoint.low a.outputFits _

def output (q : Pair (f+3)) :=
  lookup (rows (scaled a q)) (BitVec.ofInt 2 (coefficient q))

theorem exact (q : Pair (f+3)) : output a q = target a q := selected q _

def replies (q : Pair (f+3)) : Tape μ l :=
  (product a q, rows (entry a q), rows (scaled a q), BitVec.ofInt 2 (coefficient q))

def program := finish (replies a) (target a) (output a) (exact a)

theorem accepted : Certified (Shared.spec (program a)) (Shared.real (program a)) :=
  Shared.accepted _

/-- Literal local shift of the two shares, with final row narrowing. -/
theorem algorithm4 (q : Pair (f+3)) (m : Fin 3 → Full μ) :
    (shifted (2*μ+2+d) (52-d) (entry a q) m q).setWidth l =
      BitVec.ofInt l (Shift.floorValue (52-d) (entry a q (slot q)) -
        Shift.carry (52-d) (m (slot q)) (entry a q (slot q) - m (slot q))) := by
  have := a.shiftFits
  rw [shifted_exact _ _ _ (by omega), FixedPoint.low a.outputFits]

/-- Connect the exact table semantics to the range-reduced exponential. -/
def rangeParams (b : Params μ f f l) (c : Int) (hc : 0 ≤ c ∧ c ≤ (2:Int)^f) :
    RangeExp.Params l f := ⟨target b, c, hc⟩

theorem algorithm5 (b : Params μ f f l) (c : Int) (hc : 0 ≤ c ∧ c ≤ (2:Int)^f)
    (q : RangeExp.Request l f) :
    RangeExp.expected (rangeParams b c hc) q =
      if RangeExp.value q < 8 * RangeExp.scale f then
        (output b (RangeExp.reduced q)).toInt * c / RangeExp.scale f else 0 := by
  rw [exact]
  rfl

end Exp

namespace Sin

structure Params (n d l : Nat) where
  sinWord : BitVec (n+1) → BitVec 16
  cosWord : BitVec (n+1) → BitVec 16
  cosCorr : Fin 3 → BitVec 32
  sinCorr : Fin 3 → BitVec 32
  shiftFits : d ≤ 58
  outputFits : 5+d ≤ l

variable (a : Params n d l)

abbrev Row := BitVec 64 × BitVec 64
abbrev Products := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
abbrev Tape (d : Nat) := Products × Triple Row × Triple (BitVec (5+d)) × BitVec 2 × BitVec (5+d)

def products (q : Pair (n+1)) : Products :=
  let mul := fun x y : BitVec 16 => BitVec.ofInt 32 (x.toInt * y.toInt)
  (mul (a.sinWord q.1) (a.cosWord q.2), mul (a.cosWord q.1) (a.sinWord q.2),
   mul (a.cosWord q.1) (a.cosWord q.2), mul (a.sinWord q.1) (a.sinWord q.2))

def terms (q : Pair (n+1)) (i : Fin 3) : Row :=
  let v := products a q
  (BitVec.ofInt 64 ((v.1 + v.2.1).toInt * (a.cosCorr i).toInt),
   BitVec.ofInt 64 ((v.2.2.1 - v.2.2.2).toInt * (a.sinCorr i).toInt))

def entry (q : Pair (n+1)) (i : Fin 3) := (terms a q i).1 + (terms a q i).2

def scaled (q : Pair (n+1)) (i : Fin 3) : BitVec (5+d) :=
  BitVec.ofInt _ (Shift.floorValue (58-d) (entry a q i))

def lookupWord (q : Pair (n+1)) :=
  lookup (rows (scaled a q)) (BitVec.ofInt 2 (coefficient q))

def target (q : Pair (n+1)) := BitVec.ofInt l (scaled a q (slot q)).toInt

def output (q : Pair (n+1)) := (lookupWord a q).signExtend l

theorem exact (q : Pair (n+1)) : output a q = target a q := by
  have h : (output a q).toInt = (scaled a q (slot q)).toInt := by
    unfold output lookupWord
    rw [BitVec.toInt_signExtend_of_le a.outputFits, selected]
  exact (BitVec.ofInt_toInt (x:=output a q)).symm.trans (congrArg (BitVec.ofInt l) h)

def replies (q : Pair (n+1)) : Tape d :=
  (products a q, rows (terms a q), rows (scaled a q),
   BitVec.ofInt 2 (coefficient q), lookupWord a q)

def program := finish (replies a) (target a) (output a) (exact a)

theorem accepted : Certified (Shared.spec (program a)) (Shared.real (program a)) :=
  Shared.accepted _

theorem algorithm6 (q : Pair (n+1)) (m : Fin 3 → BitVec 64) :
    ((shifted (5+d) (58-d) (entry a q) m q).signExtend l).toInt =
      (BitVec.ofInt (5+d) (Shift.floorValue (58-d) (entry a q (slot q)) -
        Shift.carry (58-d) (m (slot q)) (entry a q (slot q) - m (slot q)))).toInt := by
  have := a.shiftFits
  rw [BitVec.toInt_signExtend_of_le a.outputFits, shifted_exact _ _ _ (by omega)]

end Sin
end Study.GEO.Tables
