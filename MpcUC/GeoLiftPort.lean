import MpcUC.GeoLift
import MpcUC.Uniform

/-!
GEO Algorithm 2 with the quarter-range MW call specialized to one BitMul.
Each BitMul is implemented using one ideal OT. The first observed transfer
is simulated before delivery of the final local arithmetic share.
-/
set_option autoImplicit false
namespace Study.GEO.Lift
open PortUC

structure Wide extends Request where
  divides : 4 * B ∣ 2 * H

abbrev Word := BitVec 2

/-- A local reduction of one original share to the intermediate ring. -/
def reduce (H w : Int) := w % (4 * H)

def bit (H : Int) (p : Bool) (y : Int) : Bool :=
  if p then decide (y ≥ 2 * H) else decide ((y - H) % (4 * H) ≥ 2 * H)

def value (x y : Bool) : Word := if x && y then 1 else 0

private theorem quarter {H a b : Int} (ha : 0 ≤ a ∧ a < 4 * H)
    (hb : 0 ≤ b ∧ b < 4 * H)
    (hx : -H ≤ signed (2 * H) a b ∧ signed (2 * H) a b < H) :
    BitVec.ofInt 2 (mw (2 * H) a b) =
      value (bit H false a) (bit H true b) + delta H a := by
  have sum : (a + b) % (2 * (2 * H)) =
      if a + b ≥ 4 * H then a + b - 4 * H else a + b := by
    rw [show 2 * (2 * H) = 4 * H by omega]
    split
    · rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have shift : (a - H) % (4 * H) = if a ≥ H then a - H else a - H + 4 * H := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only [signed] at hx
  have good : (a - H) % (4 * H) + b ≥ 2 * (2 * (2 * H)) - 2 * H ↔
      (a - H) % (4 * H) ≥ 2 * H ∧ b ≥ 2 * H := by omega
  rw [theorem1 (B := H) (by omega) (by omega) (by omega) hx]
  simp only [value, bit, delta, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq, show 2 * (2 * H) = 4 * H by omega] at good ⊢
  simp only [good]
  split <;> split <;> rfl

def y₀ (q : Wide) := reduce q.B q.a
def y₁ (q : Wide) := reduce q.B q.b

def firstVal (q : Wide) := value (bit q.B false (y₀ q)) (bit q.B true (y₁ q))
def lastVal (q : Wide) :=
  value (bit q.B false (hat q.B (y₀ q))) (bit q.B true (hat q.B (y₁ q)))
def offset (H y : Int) : Word := 1 - delta H (hat H y)

def target (q : Wide) : Int := mw q.B (q.a % (2 * q.B)) (q.b % (2 * q.B))

private theorem cast_sub (x y : Int) :
    BitVec.ofInt 2 (x - y) = BitVec.ofInt 2 x - BitVec.ofInt 2 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem target_eq (q : Wide) :
    BitVec.ofInt 2 (target q) =
      firstVal q + delta q.B (y₀ q) - (offset q.B (y₀ q) - lastVal q) := by
  have hB := q.hB
  have hd := q.divides
  have hx := q.hx
  have hs := narrow_signed (H := 2 * q.B) (J := q.H) (a := q.a) (b := q.b)
    (by omega) (by rw [show 2 * (2 * q.B) = 4 * q.B by omega]; exact hd) (by omega)
  rw [show 2 * (2 * q.B) = 4 * q.B by omega] at hs
  have valid (x : Int) : 0 ≤ reduce q.B x ∧ reduce q.B x < 4 * q.B :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have eq := quarter (valid q.a) (valid q.b) (by unfold reduce; rw [hs]; exact hx)
  have hb : BitVec.ofInt 2 (bias q.B (y₀ q)) = delta q.B (hat q.B (y₀ q)) := by
    unfold bias delta
    split <;> rfl
  have hp : BitVec.ofInt 2 (product q.B (y₀ q) (y₁ q)) = lastVal q := by
    simp only [product, lastVal, value, bit, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq]
    change _ = if star q.B (y₀ q) ≥ 2 * q.B ∧ hat q.B (y₁ q) ≥ 2 * q.B then 1 else 0
    split <;> rfl
  unfold target
  rw [← algorithm2_correct q.toRequest hd]
  change BitVec.ofInt 2 (mw (2 * q.B) (y₀ q) (y₁ q) -
    (1 - bias q.B (y₀ q) - product q.B (y₀ q) (y₁ q))) = _
  rw [cast_sub, cast_sub, cast_sub, hb, hp]
  unfold y₀ y₁
  rw [eq]
  rfl

/-- The ideal receiver chooses its local bit. The sender keeps m. -/
def offers (x : Bool) (m : Word) : IdealOT.Offer Word := (0 - m, value x true - m)

def transfer (x y : Bool) (m : Word) : Word := IdealOT.receive (offers x m) y

theorem transfer_correct (x y : Bool) (m : Word) : transfer x y m = value x y - m := by
  cases x <;> cases y <;> rfl

inductive Log where
  | sender (input : Bool) (mask : Word) (pair : IdealOT.Offer Word)
  | receiver (choice : Bool) (reply : Word)

def log (p x : Bool) (r : Word) : Log :=
  if p then .receiver x r else .sender x r (offers x r)

structure First where
  localInput : StartLeak
  transcript : Log
  mwShare : Word

structure Last where
  transcript : Log
  adjustment : Word
  out : Word

def localInput (p : Bool) (q : Wide) : StartLeak := ⟨q.H, q.B, atParty p (q.a, q.b)⟩

def first (p : Bool) (l : StartLeak) (r : Word) : First :=
  let y := reduce l.B l.input
  ⟨l, log p (bit l.B p y) r, r + (if p then 0 else delta l.B y)⟩

def last (p : Bool) (l : StartLeak) (t o : Word) : Last :=
  let y := reduce l.B l.input
  ⟨log p (bit l.B p (hat l.B y)) t, (if p then 0 else offset l.B y) - t, o⟩

/-- The two transfers use fresh independent masks. Only P₀ adjusts for the
local indicator bits. Neither party receives the other party's OT log. -/
def run (p : Bool) (q : Wide) (m n : Word) : Outputs × First × Last :=
  let r := transfer (bit q.B false (y₀ q)) (bit q.B true (y₁ q)) m
  let t := transfer (bit q.B false (hat q.B (y₀ q))) (bit q.B true (hat q.B (y₁ q))) n
  let o := (m + delta q.B (y₀ q) - (offset q.B (y₀ q) - n), r - (0 - t))
  let l := localInput p q
  (o, first p l (atParty p (m,r)), last p l (atParty p (n,t)) (atParty p o))

def service (p : Bool) : Port Wide Outputs First Last := fun q =>
  (uniform 2).bind fun m => (uniform 2).bind fun n => .pure (run p q m n)

def split (q : Wide) (m : Word) : Outputs := (m, BitVec.ofInt 2 (target q) - m)

def post (q : Wide) (o : Outputs) : Prop := ((o.1 + o.2).toNat : Int) = target q
def sample (q : Wide) := (uniform 2).bind fun m => .pure (split q m)

theorem sample_ok (q : Wide) : (sample q).All (post q) := by
  have h (m : Word) : post q (split q m) := by
    simp only [post, split]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
    unfold target mw
    split <;> split <;> rfl
  exact ⟨⟨h _, h _⟩, ⟨h _, h _⟩⟩

def spec : Spec Wide Outputs StartLeak Word :=
  Spec.ofShares sample post sample_ok localInput (fun p o => atParty p o)
    (fun _ l o => (l, o))

/-- The simulator samples its first local product share before learning
the final output. It then solves the local correction equation for the
second product share. -/
def finish (p : Bool) (l : StartLeak) (r o : Word) : Last :=
  let c := (first p l r).mwShare - o
  let k := if p then 0 else offset l.B (reduce l.B l.input)
  last p l (k - c) o

def plan (p : Bool) (l : StartLeak) : Draw (First × (Word → Last)) :=
  (uniform 2).bind fun r => .pure (first p l r, finish p l r)

def combinedIdeal (p : Bool) : Port Wide Outputs (StartLeak × Word) Unit := fun q =>
  (sample q).bind fun o => .pure (o, (localInput p q, atParty p o), ())

def simulate (p : Bool) (l : StartLeak × Word) : Draw (First × Last) :=
  (uniform 2).bind fun r => .pure (first p l.1 r, finish p l.1 r l.2)

theorem causal (p : Bool) : SplitLaw (simulate p) id (plan p) := by
  intro l f
  simp only [simulate, plan, Draw.expect_bind, Draw.expect, id]

private def shift (q : Wide) (m : Word) := m + delta q.B (y₀ q) - offset q.B (y₀ q)
private def localShare (p : Bool) (q : Wide) (m : Word) := if p then firstVal q - m else m

private def result (p : Bool) (q : Wide) (x r : Word) : Outputs × First × Last :=
  let l := localInput p q
  let o := split q x
  (o, first p l r, finish p l r (atParty p o))

private theorem paired (p : Bool) (q : Wide) (m n : Word) :
    run p q m n = result p q (n + shift q m) (localShare p q m) := by
  have h₀ : m + delta q.B (y₀ q) - (offset q.B (y₀ q) - n) = n + shift q m := by
    unfold shift
    grind
  have h₁ : firstVal q - m - (0 - (lastVal q - n)) =
      BitVec.ofInt 2 (target q) - (n + shift q m) := by
    rw [target_eq]
    unfold shift
    grind
  simp only [run, result, transfer_correct, split]
  unfold firstVal lastVal at h₁
  rw [h₀, h₁]
  cases p
  · have e : offset q.B (y₀ q) - (m + delta q.B (y₀ q) - (n + shift q m)) = n := by
      unfold shift
      grind
    simp only [localShare, atParty, Bool.false_eq_true, ↓reduceIte, finish, first, localInput]
    unfold y₀ at e
    rw [e]
  · have e : (0 : Word) - (firstVal q - m + 0 -
        (BitVec.ofInt 2 (target q) - (n + shift q m))) = lastVal q - n := by
      rw [← h₁]
      unfold firstVal lastVal
      grind
    simp only [localShare, atParty, ↓reduceIte, finish, first]
    rw [e]
    rfl

theorem certified (p : Bool) : LocalLaw (service p) (combinedIdeal p) (simulate p) := by
  intro q f
  let score := fun x r => f (result p q x r)
  simp only [service, Draw.expect_bind, Draw.expect, paired]
  change ((uniform 2).expect fun m => (uniform 2).expect fun n =>
    score (n + shift q m) (localShare p q m)) = _
  calc
    _ = (uniform 2).expect (fun m => (uniform 2).expect fun x =>
          score x (localShare p q m)) := by
      apply Draw.congr
      intro m
      exact uniform_add (shift q m) fun x => score x (localShare p q m)
    _ = (uniform 2).expect (fun x => (uniform 2).expect fun m =>
          score x (localShare p q m)) :=
      Draw.exchange _ _ (fun m x => score x (localShare p q m))
    _ = (uniform 2).expect (fun x => (uniform 2).expect (score x)) := by
      apply Draw.congr
      intro x
      cases p
      · rfl
      · exact uniform_sub (firstVal q) (score x)
    _ = _ := by
      simp only [combinedIdeal, sample, simulate, Draw.expect_bind, Draw.expect]
      rfl

theorem accepted : Certified spec service :=
  ⟨fun p => (certified p).delay (causal p)⟩

end Study.GEO.Lift
