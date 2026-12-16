import MpcUC.Authoring
import MpcUC.CrypTen.SPK

/-!
# Two-party A2B with an ideal word-AND at each private gate

Each input word is first split into two XOR shares. The six-level prefix
adder needs one private AND for the initial generate bits and two more
per level. Each of these 13 ANDs returns an independent fresh XOR sharing.
All subsequent local operations are deterministic. The observed record
at finish contains the party's two input-wire shares, all 13 gate-output
shares and its output. With the local submission, these also determine
its gate inputs and the other share of the word it supplied.

This is an atomic staged hybrid. It imposes no delivery schedule inside
a call and makes no claim about a concrete AND protocol or share dealer.
-/
set_option autoImplicit false
namespace CrypTen.SPKShares
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open SPK (Word State)

abbrev Pair := Word × Word
abbrev Gates := State × State × State × State × State × State
abbrev Rest := Word × Word × Gates
abbrev Tape := Word × Rest
abbrev Early := Word
abbrev Late := Tape × Word

private theorem cancel (x y : Word) : x ^^^ (x ^^^ y) = y := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem swap (w x y z : Word) :
    (w ^^^ x) ^^^ (y ^^^ z) = (w ^^^ y) ^^^ (x ^^^ z) := by
  ac_rfl

private theorem mask_xor (x y m : Word) :
    ((x ^^^ y) &&& m) = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, Bool.and_xor_distrib_right]

private theorem xor_uniform (x : Word) (f : Word → Rat) :
    (uniform 64).expect (fun r => f (x ^^^ r)) = (uniform 64).expect f :=
  uniform_perm (fun r => x ^^^ r) (fun r => x ^^^ r) (cancel x) (cancel x) f

/-- Independent masks for all coordinates of a tuple. -/
class Masks (A : Type) where
  draw : Draw A
  mix : A → A → A
  undo : ∀ (x r : A), mix r (mix x r) = x
  perm : ∀ (x : A) (f : A → Rat),
    draw.expect (fun r => f (mix x r)) = draw.expect f

open Masks
instance : Masks Word where
  draw := uniform 64
  mix x r := x ^^^ r
  undo x r := by rw [BitVec.xor_comm x, cancel]
  perm := xor_uniform

instance {A B : Type} [Masks A] [Masks B] : Masks (A × B) where
  draw := (draw (A:=A)).bind fun a => (draw (A:=B)).bind fun b => .pure (a,b)
  mix x r := (mix x.1 r.1, mix x.2 r.2)
  undo x r := Prod.ext (undo x.1 r.1) (undo x.2 r.2)
  perm := by
    intro x f
    simp only [Draw.expect_bind, Draw.expect]
    rw [← perm x.1 (fun a => (draw (A:=B)).expect fun b => f (a,b))]
    apply Draw.congr
    intro a
    exact perm x.2 (fun b => f (mix x.1 a, b))

/-- The two private ANDs of a round share their first operand. -/
def operands (d : Fin 6) (s : State) : Word × State :=
  (s.2 &&& SPK.targets d, SPK.fan d s.1, SPK.fan d s.2)

theorem operands_mix (d : Fin 6) (s t : State) :
    operands d (mix s t) = mix (operands d s) (operands d t) := by
  change operands d (s.1 ^^^ t.1, s.2 ^^^ t.2) = _
  unfold operands
  simp only [SPK.fan_xor, mask_xor]
  rfl

def gates (d : Fin 6) (s : State) : State :=
  let a := operands d s
  (a.1 &&& a.2.1, a.1 &&& a.2.2)

/-- Each party uses just its local state and the shares returned by the two ANDs. -/
def advance (d : Fin 6) (s u : State) : State :=
  (s.1 ^^^ u.1, (s.2 &&& ~~~(SPK.targets d)) ^^^ u.2)

theorem advance_mix (d : Fin 6) (s t u v : State) :
    advance d (mix s t) (mix u v) = mix (advance d s u) (advance d t v) := by
  apply Prod.ext
  · exact swap _ _ _ _
  · change ((s.2 ^^^ t.2) &&& ~~~(SPK.targets d)) ^^^ (u.2 ^^^ v.2) =
      ((s.2 &&& ~~~(SPK.targets d)) ^^^ u.2) ^^^ ((t.2 &&& ~~~(SPK.targets d)) ^^^ v.2)
    rw [mask_xor, swap]

theorem advance_gates (d : Fin 6) (s : State) :
    advance d s (gates d s) = SPK.step d s := rfl

def route (s : State) (u : Gates) : State :=
  let a := advance 0 s u.1
  let b := advance 1 a u.2.1
  let c := advance 2 b u.2.2.1
  let d := advance 3 c u.2.2.2.1
  let e := advance 4 d u.2.2.2.2.1
  advance 5 e u.2.2.2.2.2

private theorem route_mix (s t : State) (u v : Gates) :
    route (mix s t) (mix u v) = mix (route s u) (route t v) := by
  have pair {A B : Type} [Masks A] [Masks B] (l r : A × B) :
      mix l r = (mix l.1 r.1, mix l.2 r.2) := rfl
  simp only [route, pair u v, pair u.2 v.2, pair u.2.2 v.2.2,
    pair u.2.2.2 v.2.2.2, pair u.2.2.2.2 v.2.2.2.2, advance_mix]

def schedule (s : State) : Gates :=
  let a := SPK.step 0 s
  let b := SPK.step 1 a
  let c := SPK.step 2 b
  let d := SPK.step 3 c
  let e := SPK.step 4 d
  (gates 0 s, gates 1 a, gates 2 b, gates 3 c, gates 4 d, gates 5 e)

private theorem route_schedule (s : State) : route s (schedule s) = SPK.tree s := by
  simp only [route, schedule, advance_gates, SPK.tree]

/-- The reconstructed values on all shared wires. -/
def wires (q : Pair) : Tape :=
  let g := q.1 &&& q.2
  (q.1, q.2, g, schedule (g, q.1 ^^^ q.2))

/-- A single party computes its output share from its own wire shares. -/
def evaluate (t : Tape) : Word :=
  let p := t.1 ^^^ t.2.1
  p ^^^ ((route (t.2.2.1,p) t.2.2.2).1 <<< 1)

theorem evaluate_wires (q : Pair) : evaluate (wires q) = q.1 + q.2 := by
  simp only [evaluate, wires, route_schedule]
  exact SPK.add_eq _ _

theorem evaluate_mix (s t : Tape) :
    evaluate (mix s t) = evaluate s ^^^ evaluate t := by
  have unpack : mix s t =
      (s.1 ^^^ t.1,s.2.1 ^^^ t.2.1,s.2.2.1 ^^^ t.2.2.1,mix s.2.2.2 t.2.2.2) := rfl
  rw [unpack]
  simp only [evaluate, swap s.1 t.1 s.2.1 t.2.1]
  rw [show (s.2.2.1 ^^^ t.2.2.1, s.1 ^^^ s.2.1 ^^^ (t.1 ^^^ t.2.1)) =
      mix (s.2.2.1,s.1 ^^^ s.2.1) (t.2.2.1,t.1 ^^^ t.2.1) from rfl,
    route_mix]
  have first (a b : State) : (mix a b).1 = a.1 ^^^ b.1 := rfl
  rw [first, BitVec.shiftLeft_xor_distrib, swap]

/-- Rank zero receives the independent pads, rank one the complementary wires. -/
def outputs (q : Pair) (t : Tape) : Pair :=
  (evaluate t, evaluate (mix (wires q) t))

theorem reconstruct (q : Pair) (t : Tape) :
    (outputs q t).1 ^^^ (outputs q t).2 = q.1 + q.2 := by
  simp only [outputs, evaluate_mix, evaluate_wires]
  rw [BitVec.xor_comm (q.1 + q.2), cancel]

def sample (q : Pair) : Draw Pair :=
  (uniform 64).bind fun m => .pure (m, (q.1 + q.2) ^^^ m)

def post (q o : Pair) := o.1 ^^^ o.2 = q.1 + q.2

def contract : Contract Word Pair Word where
  inputs := Inputs.pair Word
  sample := sample
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, post]
    generalize uniform 64 = d
    induction d with
    | pure m => rw [Draw.All, BitVec.xor_comm (q.1 + q.2), cancel]
    | coin _ _ l r => exact ⟨l,r⟩

def observed (p : Bool) (q : Pair) (t : Tape) : Tape :=
  if p then mix (wires q) t else t

open Contract (own)

def real (p : Bool) : Port Pair Pair Early Late := fun q =>
  (draw (A:=Tape)).bind fun u =>
    let t := observed p q u
    .pure (outputs q u, own p q, t, evaluate t)

theorem correct (p : Bool) : Correct (real p) post := by
  intro q
  simp only [real, Draw.all_bind, Draw.All]
  generalize draw (A:=Tape) = d
  induction d with
  | pure t => exact reconstruct q t
  | coin _ _ l r => exact ⟨l,r⟩

/-! ## Conditional simulation

Fix the second input wire and all 13 private gate replies. The set bits
of each round update by XOR with its first gate reply. Thus the remaining
first wire shares a one-to-one relation with the final output.
-/

private theorem route_first (s p p' : Word) (u : Gates) :
    (route (s,p) u).1 = (route (s,p') u).1 := rfl

def offset (r : Rest) : Word :=
  r.1 ^^^ ((route (r.2.1,0) r.2.2).1 <<< 1)

private theorem evaluate_pair (x : Word) (r : Rest) :
    evaluate (x,r) = x ^^^ offset r := by
  simp only [evaluate, offset]
  rw [route_first _ _ 0, BitVec.xor_assoc]

def recover (r : Rest) (o : Word) : Tape := (o ^^^ offset r,r)

theorem recover_eval (u : Tape) : recover u.2 (evaluate u) = u := by
  rcases u with ⟨x,r⟩
  simp only [recover, evaluate_pair, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

def plan (_p : Bool) (x : Word) : Draw (Early × (Word → Late)) :=
  (draw (A:=Rest)).bind fun r => .pure (x, fun o => (recover r o,o))

private def pairAt (p : Bool) (q : Pair) (v : Word) : Pair :=
  if p then ((q.1+q.2) ^^^ v,v) else (v,(q.1+q.2) ^^^ v)

private theorem outputs_at (p : Bool) (q : Pair) (t : Tape) :
    outputs q t = pairAt p q (evaluate (observed p q t)) := by
  cases p <;> simp [pairAt, outputs, observed, evaluate_mix, evaluate_wires, cancel]

private theorem own_at (p : Bool) (q : Pair) (v : Word) :
    own p (pairAt p q v) = v := by
  cases p <;> rfl

private theorem sample_at (p : Bool) (q : Pair) (f : Pair → Rat) :
    (sample q).expect f = (uniform 64).expect fun v => f (pairAt p q v) := by
  simp only [sample, Draw.expect_bind, Draw.expect]
  cases p with
  | false => rfl
  | true =>
    rw [← xor_uniform (q.1+q.2) (fun v => f (pairAt true q v))]
    simp [pairAt, cancel]

private theorem observed_uniform (p : Bool) (q : Pair) (f : Tape → Rat) :
    (draw (A:=Tape)).expect (fun t => f (observed p q t)) = draw.expect f := by
  cases p
  · rfl
  · exact perm (wires q) f

private theorem split_uniform (f : Word → Rest → Rat) :
    (draw (A:=Tape)).expect (fun t => f (evaluate t) t.2) =
    (uniform 64).expect fun y => (draw (A:=Rest)).expect (f y) := by
  change ((uniform 64).bind fun x => (draw (A:=Rest)).bind fun r => Draw.pure (x,r)).expect
    (fun t => f (evaluate t) t.2) = _
  simp only [Draw.expect_bind, Draw.expect, evaluate_pair]
  rw [Draw.exchange (uniform 64) (draw (A:=Rest)) (fun x r => f (x ^^^ offset r) r),
    Draw.exchange (uniform 64) (draw (A:=Rest)) f]
  apply Draw.congr
  intro r
  simp only [BitVec.xor_comm _ (offset r)]
  exact xor_uniform (offset r) (fun v => f v r)

/-- A single online simulator for each party. The joint law includes both
output shares, both input-wire shares held by that party and its entire
sequence of private AND replies. -/
theorem joint : contract.Matches real plan := by
  intro p q f
  let score := fun (y : Word) (r : Rest) =>
    f (pairAt p q y, own p q, recover r y, y)
  calc
    _ = (draw (A:=Tape)).expect
          (fun t => score (evaluate (observed p q t)) (observed p q t).2) := by
      simp only [real, Draw.expect_bind, Draw.expect]
      apply Draw.congr
      intro t
      unfold score
      rw [outputs_at p, recover_eval]
    _ = (draw (A:=Tape)).expect (fun t => score (evaluate t) t.2) :=
      observed_uniform p q (fun t => score (evaluate t) t.2)
    _ = (uniform 64).expect (fun y => (draw (A:=Rest)).expect (score y)) :=
      split_uniform score
    _ = _ := by
      change _ = (sample q).expect (fun o => (plan p (own p q)).expect fun v =>
        f (o, v.1, v.2 (own p o)))
      rw [sample_at p]
      simp only [plan, Draw.expect_bind, Draw.expect, own_at]
      rfl

theorem certified : Certified contract.spec real := contract.certify joint

def operator : Operator := contract.operator certified

theorem secure : Realizes operator.protocol operator.ideal := operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Pair) :
    (∃ o, Returns contract.inputs real κ p q o) ∧
    (∀ o, Returns contract.inputs real κ p q o → post q o) :=
  contract.honest correct κ p q

/-- Useful for inserting this operation in an outer staged circuit. -/
theorem marginal (p : Bool) (q : Pair) (f : Word → Rat) :
    (sample q).expect (fun o => f (own p o)) = (uniform 64).expect f := by
  rw [sample_at p]
  simp only [own_at]

end CrypTen.SPKShares
