import MpcUC.CrypTen.SPKShares
import MpcUC.CrypTen.Binary

/-!
# Arithmetic to binary conversion with 13 binary Beaver gates

The real program invokes the packed AND protocol for the initial
generate word and twice for each prefix level, with fresh independent
ideal binary triples. Both inputs get fresh XOR sharings. The entire
per-gate record, including the local triple shares and masked openings,
is retained. All gate records are released at the outer completion.

The simulator first produces the SPK wire shares conditioned on the
observer's output. It can then reconstruct every local AND request and
invoke that gate's simulator conditioned on its local output wire.
-/
set_option autoImplicit false
namespace CrypTen.SPKBeaver
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open SPK (Word State)
open SPKShares (Masks Pair Tape Gates)
open SPKShares.Masks
open Contract (own)

private def sharing {A : Type} [Masks A] (x r : A) : A × A := (r, mix x r)

/-- A block returns *all* intermediate gate outputs, with a simulator
that knows the observer's input share and its share of each gate output. -/
structure Block (A B : Type) [Masks A] [Masks B] where
  View : Type
  Coins : Type
  count : Nat
  func : A → B
  run : Bool → A × A → Draw ((B × B) × View)
  coins : Draw Coins
  simulate : Bool → A → B → Coins → View
  law : ∀ (p : Bool) (q : A × A) (f : (B × B) × View → Rat),
    (run p q).expect f =
      (draw (A:=B)).expect fun m =>
        let o := sharing (func (mix q.1 q.2)) m
        coins.expect fun u => f (o,simulate p (own p q) (own p o) u)

/-- One actual packed Beaver AND with independently drawn preprocessing. -/
def gate : Block Pair Word where
  View := Pair × Beaver.Late 64
  Coins := Beaver.Coins 64
  count := 1
  func q := q.1 &&& q.2
  run := Binary.real 64
  coins := Beaver.coins 64
  simulate p x y r := (x,Binary.simulate p x r y)
  law := by
    intro p q f
    have h := Binary.joint 64 p q f
    simp only [Binary.contract, Binary.plan, Binary.sample, Draw.expect_bind, Draw.expect] at h
    exact h

variable {A B C D : Type} [Masks A] [Masks B] [Masks C] [Masks D]

/-- Apply an XOR-linear local map before the first gate. -/
def Block.pre (b : Block C B) (g : A → C)
    (hg : ∀ x y, g (mix x y) = mix (g x) (g y)) : Block A B where
  View := b.View
  Coins := b.Coins
  count := b.count
  func x := b.func (g x)
  run p q := b.run p (g q.1, g q.2)
  coins := b.coins
  simulate p x := b.simulate p (g x)
  law := by
    intro p q f
    rw [b.law, hg]
    cases p <;> rfl

private def wire (g : A → B → C) (x : A × A) (u : B × B) : C × C :=
  (g x.1 u.1, g x.2 u.2)

omit [Masks A] [Masks B] [Masks C] in
private theorem own_wire (g : A → B → C) (p : Bool) (x : A × A) (u : B × B) :
    own p (wire g x u) = g (own p x) (own p u) := by cases p <;> rfl

private def zip (u : B × B) (v : D × D) : (B × D) × (B × D) :=
  ((u.1,v.1),(u.2,v.2))

omit [Masks B] [Masks D] in
private theorem own_zip (p : Bool) (u : B × B) (v : D × D) :
    own p (zip u v) = (own p u, own p v) := by cases p <;> rfl

private theorem draw_pair (f : B × D → Rat) :
    draw.expect f = (draw (A:=B)).expect fun u => (draw (A:=D)).expect fun v => f (u,v) := by
  change ((draw (A:=B)).bind fun u => (draw (A:=D)).bind fun v => Draw.pure (u,v)).expect f = _
  simp only [Draw.expect_bind, Draw.expect]

private theorem mix_pair (x : B) (y : D) (u : B) (v : D) :
    sharing (x,y) (u,v) = zip (sharing x u) (sharing y v) := rfl

/-- Use only local wire shares to build the next block's request.
The proof keeps both views correlated with both parties' wire shares. -/
def Block.seq (a : Block A B) (b : Block C D) (g : A → B → C)
    (hg : ∀ x y u v, g (mix x y) (mix u v) = mix (g x u) (g y v)) :
    Block A (B × D) where
  View := a.View × b.View
  Coins := a.Coins × b.Coins
  count := a.count + b.count
  func x := (a.func x, b.func (g x (a.func x)))
  run p q :=
    (a.run p q).bind fun u =>
      (b.run p (wire g q u.1)).bind fun v =>
        .pure (zip u.1 v.1, u.2, v.2)
  coins := a.coins.bind fun u => b.coins.bind fun v => .pure (u,v)
  simulate p x y k :=
    (a.simulate p x y.1 k.1,b.simulate p (g x y.1) y.2 k.2)
  law := by
    intro p q f
    have wire_eq (m : B) :
        let r := wire g q (sharing (a.func (mix q.1 q.2)) m)
        mix r.1 r.2 = g (mix q.1 q.2) (a.func (mix q.1 q.2)) := by
      simp only [wire, sharing, ← hg]
      exact congrArg _ (Masks.undo _ _)
    simp only [Draw.expect_bind, Draw.expect]
    rw [a.law, draw_pair]
    apply Draw.congr
    intro m
    simp only [b.law, wire_eq, own_wire, mix_pair, own_zip]
    exact Draw.exchange a.coins (draw (A:=D)) _

/-- One prefix round has two packed ANDs on the same local state. -/
def round (d : Fin 6) : Block State State :=
  let first (x : State) := ((SPKShares.operands d x).1, (SPKShares.operands d x).2.1)
  let second (x : State) := ((SPKShares.operands d x).1, (SPKShares.operands d x).2.2)
  have linear : ∀ x y, first (mix x y) = mix (first x) (first y) := by
    intro x y
    simp only [first, SPKShares.operands_mix]
    rfl
  (gate.pre first linear).seq gate (fun x _ => second x) (by
    intro x y _ _
    simp only [second, SPKShares.operands_mix]
    rfl)

theorem round_func (d : Fin 6) (s : State) : (round d).func s = SPKShares.gates d s := rfl

def prepend (d : Fin 6) (b : Block State B) : Block State (State × B) :=
  (round d).seq b (SPKShares.advance d) (SPKShares.advance_mix d)

def levels : Block State Gates :=
  prepend 0 (prepend 1 (prepend 2 (prepend 3 (prepend 4 (round 5)))))

theorem levels_func (s : State) : levels.func s = SPKShares.schedule s := rfl

/-- One generate gate followed by all six levels of the circuit. -/
def circuit : Block Pair (Word × Gates) :=
  gate.seq levels (fun i a => (a,i.1 ^^^ i.2)) (by
    intro x y u v
    refine Prod.ext rfl ?_
    change (x.1 ^^^ y.1) ^^^ (x.2 ^^^ y.2) = (x.1 ^^^ x.2) ^^^ (y.1 ^^^ y.2)
    ac_rfl)

theorem count : circuit.count = 13 := rfl

theorem circuit_func (q : Pair) : circuit.func q = (SPKShares.wires q).2.2 := rfl

abbrev Early := Word

section Wiring
variable (b : Block Pair (Word × Gates))
abbrev Result := SPKShares.Late × b.View

/-- The output and complete record from running both parties' local wires. -/
def finish (p : Bool) (q : Pair) (x y : Tape) (v : b.View) : Pair × Early × Result b :=
  let t := own p (x,y)
  ((SPKShares.evaluate x,SPKShares.evaluate y), own p q, (t,SPKShares.evaluate t), v)

/-- Independently share each input. Execute the block on its two local submissions,
then recover the two output words from the corresponding local wires. -/
def run (p : Bool) : Port Pair Pair Early (Result b) := fun q =>
  (draw (A:=Pair)).bind fun i =>
    let request := sharing q i
    (b.run p request).bind fun r =>
      let x := (request.1.1, request.1.2, r.1.1)
      let y := (request.2.1, request.2.2, r.1.2)
      .pure (finish b p q x y r.2)

def expand (p : Bool) (t : Tape) (k : b.Coins) : b.View :=
  b.simulate p (t.1,t.2.1) t.2.2 k

def sim (p : Bool) (x : Word) : Draw (Early × (Word → Result b)) :=
  (SPKShares.plan p x).bind fun a =>
    b.coins.bind fun k =>
      .pure (a.1, fun y => (a.2 y,expand b p (a.2 y).1 k))

private theorem group (f : Tape → Rat) :
    draw.expect f = (draw (A:=Pair)).expect fun i =>
      (draw (A:=Word × Gates)).expect fun g => f (i.1,i.2,g) := by
  simp only [draw_pair]

/-- Substituting the real gates preserves the wire law. The additional
transcript is simulated using only the observed party's own wire values. -/
private theorem gate_sim (hb : ∀ r, b.func r = (SPKShares.wires r).2.2)
    (p : Bool) (q : Pair) (f : Pair × Early × Result b → Rat) :
    (run b p q).expect f = (SPKShares.real p q).expect fun z =>
      b.coins.expect fun k => f (z.1,z.2.1,z.2.2,expand b p z.2.2.1 k) := by
  simp only [run, SPKShares.real, Draw.expect_bind, Draw.expect]
  rw [group]
  apply Draw.congr
  intro i
  rw [b.law]
  apply Draw.congr
  intro g
  rw [show mix (sharing q i).1 (sharing q i).2 = q from undo q i, hb]
  apply Draw.congr
  intro k
  cases p <;> rfl

private theorem simulated (hb : ∀ r, b.func r = (SPKShares.wires r).2.2) :
    SPKShares.contract.Matches (run b) (sim b) := by
  intro p q f
  rw [gate_sim b hb, SPKShares.joint p q]
  simp only [sim, Draw.expect_bind, Draw.expect]

end Wiring

abbrev Late := Result circuit

def real : Bool → Port Pair Pair Early Late := run circuit
def plan : Bool → Word → Draw (Early × (Word → Late)) := sim circuit

theorem gate_law (p : Bool) (q : Pair) (f : Pair × Early × Late → Rat) :
    (real p q).expect f = (SPKShares.real p q).expect fun z =>
      circuit.coins.expect fun k => f (z.1,z.2.1,z.2.2,expand circuit p z.2.2.1 k) :=
  gate_sim circuit circuit_func p q f

theorem joint : SPKShares.contract.Matches real plan := simulated circuit circuit_func

theorem certified : Certified SPKShares.contract.spec real :=
  SPKShares.contract.certify joint

theorem correct (p : Bool) : Correct (real p) SPKShares.post := certified.correct p

def operator : Operator := SPKShares.contract.operator certified

theorem secure : Realizes operator.protocol operator.ideal := operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Pair) :
    (∃ o, Returns SPKShares.contract.inputs real κ p q o) ∧
    (∀ o, Returns SPKShares.contract.inputs real κ p q o → SPKShares.post q o) :=
  ⟨returns_exists _ certified κ p q, fun _ h => h.post certified⟩

end CrypTen.SPKBeaver
