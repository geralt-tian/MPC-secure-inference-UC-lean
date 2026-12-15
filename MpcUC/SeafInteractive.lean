import MpcUC.Interactive
import MpcUC.Registry

/-!
SEAF Algorithm 2 as three separately scheduled ideal-call activations.
The two parties first call Comp&Eq, then use the two directions of ideal
bit OT to implement shared AND. An unused private coin tape is sampled
with the comparison. Each mask enters the local record only when its
sender acts. No concrete network OT or malicious behavior is modeled.

At comparison the ideal observer receives precisely SEAF.StartLeak.
The first transfer gives it only a public tick. The second transfer
releases the observed party's second output bit, as in SEAF.stagedIdeal.
-/
set_option autoImplicit false
namespace Study.SEAF.Messages
open PortUC
open PortUC.Interactive

inductive Command where
  | compare (q : Request)
  | forward
  | reverse

inductive Reply where
  | ok
  | result (outputs : Outputs)
  | rejected

/-- The receiver never sees both offerings. The sender never sees the choice. -/
inductive Record where
  | sent (input : AndInput) (mask : Bool) (pair : IdealOT.Offer Bool)
  | received (input : AndInput) (choice reply : Bool)

inductive Event where
  | comparison (e : Early)
  | first (r : Record)
  | second (r : Record) (out : Bits)
  | rejected

inductive Disclosure where
  | comparison (l : StartLeak)
  | tick
  | delivery (b : Bool)
  | rejected

/-- Private tapes for the two distinct senders. -/
structure Pending where
  inputs : AndInput × AndInput
  left : Bool
  right : Bool

inductive State where
  | ready
  | pending (t : Pending)
  | sent (t : Pending) (reply₁ : Bool)
  | closed

inductive IdealState where
  | ready
  | pending (o : Outputs) (b : Bool)
  | sent (o : Outputs) (b : Bool)
  | closed

private def fair : Draw Bool := .coin (.pure false) (.pure true)

def offer (a : AndInput) (r : Bool) : IdealOT.Offer Bool := (r, r ^^ a.eqShare)

/-- The first OT goes from party zero to party one. -/
def forwardBit (t : Pending) : Bool :=
  IdealOT.receive (offer t.inputs.1 t.left) t.inputs.2.msb

/-- The second OT goes from party one to party zero. -/
def reverseBit (t : Pending) : Bool :=
  IdealOT.receive (offer t.inputs.2 t.right) t.inputs.1.msb

def localOut (a : AndInput) (mask reply : Bool) : Bits :=
  (a.dreluShare, (a.eqShare && a.msb) ^^ mask ^^ reply)

def assemble (t : Pending) (reply₁ : Bool) : Outputs :=
  (localOut t.inputs.1 t.left (reverseBit t), localOut t.inputs.2 t.right reply₁)

def firstRecord (p : Bool) (t : Pending) : Record :=
  if p then .received t.inputs.2 t.inputs.2.msb (forwardBit t)
  else .sent t.inputs.1 t.left (offer t.inputs.1 t.left)

def secondRecord (p : Bool) (t : Pending) : Record :=
  if p then .sent t.inputs.2 t.right (offer t.inputs.2 t.right)
  else .received t.inputs.1 t.inputs.1.msb (reverseBit t)

/-- Illegal commands and repeated deliveries reveal only rejection and
leave the current state intact. -/
def realMachine (p : Bool) : Machine Command Reply Event State where
  init := .ready
  step s cmd := match s, cmd with
    | .ready, .compare q =>
      (F p q).bind fun z => fair.bind fun r => fair.bind fun t =>
        .pure (.pending ⟨andRequests q z.1, r, t⟩, .ok, .comparison z.2.1)
    | .pending t, .forward =>
      .pure (.sent t (forwardBit t), .ok, .first (firstRecord p t))
    | .sent t b, .reverse =>
      let o := assemble t b
      .pure (.closed, .result o, .second (secondRecord p t) (atParty p o))
    | _, _ => .pure (s, .rejected, .rejected)

def idealMachine (p : Bool) : Machine Command Reply Disclosure IdealState where
  init := .ready
  step s cmd := match s, cmd with
    | .ready, .compare q => (stagedIdeal p q).bind fun z =>
      .pure (.pending z.1 z.2.2, .ok, .comparison z.2.1)
    | .pending o b, .forward => .pure (.sent o b, .ok, .tick)
    | .sent o b, .reverse => .pure (.closed, .result o, .delivery b)
    | _, _ => .pure (s, .rejected, .rejected)

/-- The first simulated OT record uses a fresh local mask for party zero
or a fresh selected reply for party one. The choice of role is public. -/
structure Memory where
  input : AndInput
  first : Bool

def simFirst (p : Bool) (m : Memory) : Record :=
  if p then .received m.input m.input.msb m.first
  else .sent m.input m.first (offer m.input m.first)

def simLast (p : Bool) (m : Memory) (b : Bool) : Record :=
  let u := (m.input.eqShare && m.input.msb) ^^ m.first ^^ b
  if p then .sent m.input u (offer m.input u)
  else .received m.input m.input.msb u

def simulator (p : Bool) : Simulator Disclosure Event (Option Memory) where
  init := none
  step s leak := match s, leak with
    | none, .comparison l => (plan p l).bind fun z =>
      fair.bind fun r =>
        .pure (some ⟨⟨z.1.eqShare, l.input.m, l.dreluShare⟩, r⟩, .comparison z.1)
    | some m, .tick => .pure (some m, .first (simFirst p m))
    | some m, .delivery b => .pure (none, .second (simLast p m b) (m.input.dreluShare, b))
    | _, _ => .pure (s, .rejected)

def view (p : Bool) (t : Pending) : OT.View :=
  let a := atParty p t.inputs
  let mask := atParty p (t.left, t.right)
  let reply := atParty p (reverseBit t, forwardBit t)
  ⟨p, a, mask, offer a mask, a.msb, reply, atParty p (assemble t (forwardBit t))⟩

def memory (p : Bool) (v : OT.View) : Memory :=
  ⟨v.input, if p then v.reply else v.mask⟩

/-- Execute the three legal commands, collecting the first observation
and both parties' final outputs with the observed local OT transcript. -/
def full (p : Bool) (q : Request) :
    Draw (Outputs × (Early × Unit) × (OT.View × Unit)) :=
  (F p q).bind fun z => fair.bind fun r => fair.bind fun s =>
    let t : Pending := ⟨andRequests q z.1, r, s⟩
    .pure (assemble t (forwardBit t), z.2, (view p t, ()))

/-- This transcript has the exact law of the previously checked AND backend. -/
theorem full_eq (p : Bool) (q : Request) : full p q = OT.service p q := by
  cases p <;> rfl

/-- Changing the independent local mask to the first observed OT value
preserves its distribution even conditional on the final AND output. -/
private theorem first_uniform (p : Bool) (l : Late) (g : Bool → Memory → Rat) :
    (OT.simulate p l).expect (fun z => g z.1.out.2 (memory p z.1)) =
    fair.expect (fun r => g l.out.2 ⟨⟨l.andArgs.1, l.andArgs.2, l.out.1⟩, r⟩) := by
  cases p
  · rfl
  · let f := fun r => g l.out.2 ⟨⟨l.andArgs.1, l.andArgs.2, l.out.1⟩, r⟩
    let c := l.andArgs.1 && l.andArgs.2
    change (f (c ^^ false ^^ l.andReply) + f (c ^^ true ^^ l.andReply)) / 2 =
      (f false + f true) / 2
    cases c <;> cases l.andReply <;> first | rfl | rw [Rat.add_comm]; rfl

private theorem joint (p : Bool) (q : Request)
    (g : Outputs → Bool → Memory → Early → Rat) :
    (full p q).expect (fun z => g z.1 z.2.2.1.out.2 (memory p z.2.2.1) z.2.1.1) =
    (stagedIdeal p q).expect (fun z => (plan p z.2.1).expect fun e =>
      fair.expect fun r => g z.1 z.2.2 ⟨⟨e.1.eqShare, z.2.1.input.m, z.2.1.dreluShare⟩, r⟩ e.1) := by
  rw [full_eq]
  have cert := (hybrid_certified p).chain (LocalLaw.identity (F p)) (OT.certified p)
  refine Eq.trans (cert q (fun z => g z.1 z.2.2.1.out.2 (memory p z.2.2.1) z.2.1.1)) ?_
  simp only [chainSim, stagedIdeal, delay, Draw.expect_bind, Draw.expect]
  apply Draw.congr
  intro z
  rw [causal p z.2.1]
  simp only [plan, cut, Draw.expect]
  congr 2
  all_goals exact first_uniform p _ (fun b m => g z.1 b m _)

private theorem first_eq (p : Bool) (t : Pending) :
    firstRecord p t = simFirst p (memory p (view p t)) := by
  cases p <;> rfl

private theorem second_eq (p : Bool) (t : Pending) :
    secondRecord p t = simLast p (memory p (view p t)) (view p t).out.2 := by
  have cancel (u x y : Bool) : (u ^^ x ^^ (u ^^ x ^^ y)) = y := by
    cases u <;> cases x <;> cases y <;> rfl
  have swap (u x y : Bool) : (u ^^ y ^^ (u ^^ x ^^ y)) = x := by
    cases u <;> cases x <;> cases y <;> rfl
  cases p <;> simp only [secondRecord, simLast, memory, view, assemble, atParty, localOut,
    Bool.false_eq_true, ↓reduceIte, cancel, swap]

private theorem out_eq (p : Bool) (t : Pending) :
    atParty p (assemble t (forwardBit t)) =
      ((memory p (view p t)).input.dreluShare, (view p t).out.2) := by
  cases p <;> rfl

/-- Only the proof knows how the tapes correspond to ideal outputs and
simulator memory. The running simulator never receives the private tape. -/
inductive Related (p : Bool) : State → IdealState → Option Memory → Prop where
  | ready : Related p .ready .ready none
  | pending (t : Pending) : Related p (.pending t)
      (.pending (assemble t (forwardBit t)) (view p t).out.2) (some (memory p (view p t)))
  | sent (t : Pending) : Related p (.sent t (forwardBit t))
      (.sent (assemble t (forwardBit t)) (view p t).out.2) (some (memory p (view p t)))
  | closed : Related p .closed .closed none

/-- Each of the three steps preserves the joint distribution of the reply,
observed event and related successor states. Invalid scheduling is included. -/
theorem simulation (p : Bool) :
    Simulation (realMachine p) (idealMachine p) (simulator p) (Related p) := by
  refine ⟨.ready, ?_⟩
  intro x y m hr cmd u v agree
  have reject := agree x y m hr .rejected .rejected
  cases hr with
  | ready =>
    cases cmd with
    | forward | reverse => exact reject
    | compare q =>
      let score := fun o b m e => v (.pending o b) (some m) .ok (.comparison e)
      refine Eq.trans ?_ ((joint p q score).trans ?_)
      · simp only [realMachine, full, Draw.expect_bind, Draw.expect]
        apply Draw.congr
        intro z
        apply Draw.congr
        intro r
        apply Draw.congr
        intro s
        exact agree _ _ _ (.pending ⟨andRequests q z.1, r, s⟩) .ok (.comparison z.2.1)
      · simp only [idealMachine, simulator, score, Draw.expect_bind, Draw.expect]
  | pending t =>
    cases cmd with
    | compare | reverse => exact reject
    | forward =>
      simp only [realMachine, idealMachine, simulator, Draw.expect, first_eq]
      exact agree _ _ _ (.sent t) _ _
  | sent t =>
    cases cmd with
    | compare | forward => exact reject
    | reverse =>
      simp only [realMachine, idealMachine, simulator, Draw.expect, second_eq, out_eq]
      exact agree _ _ _ .closed _ _
  | closed =>
    cases cmd <;> exact reject

theorem uc (p : Bool) : Interactive.Emulates (realMachine p) (idealMachine p) :=
  (simulation p).uc

/-- The same fixed party is observed across any interleaving. Every new
identifier starts fresh. No command reopens a closed identifier. -/
theorem sessions_uc (p : Bool) :
    Interactive.Emulates (realMachine p).sessions (idealMachine p).sessions :=
  (simulation p).sessions.uc

/-- The complete transcript of a successful three-command schedule. -/
abbrev Log := State × (Reply × Reply × Reply) × Event × Event × Event

def honestRun (p : Bool) (q : Request) : Draw Log :=
  let P := realMachine p
  (P.step P.init (.compare q)).bind fun a =>
    (P.step a.1 .forward).bind fun b =>
      (P.step b.1 .reverse).bind fun c =>
        .pure (c.1, (a.2.1, b.2.1, c.2.1), a.2.2, b.2.2, c.2.2)

/-- Split the earlier OT backend's local record according to transfer direction. -/
def logOf (p : Bool) (z : Outputs × (Early × Unit) × (OT.View × Unit)) : Log :=
  let v := z.2.2.1
  let send := Record.sent v.input v.mask v.sent
  let receive := Record.received v.input v.choice v.reply
  (.closed, (.ok, .ok, .result z.1), .comparison z.2.1.1,
    .first (if p then receive else send), .second (if p then send else receive) v.out)

theorem honest_eq (p : Bool) (q : Request) :
    honestRun p q = (OT.service p q).bind (fun z => .pure (logOf p z)) := by
  cases p <;> rfl

/-- Every tape of the actual command sequence closes with the two correct
flags after reconstructing the returned shares. -/
theorem honest_correct (p : Bool) (q : Request) :
    (honestRun p q).All (fun z =>
      z.1 = .closed ∧ z.2.1.1 = .ok ∧ z.2.1.2.1 = .ok ∧
      match z.2.1.2.2 with
      | .result o => post q o
      | _ => False) := by
  rw [honest_eq]
  simp only [Draw.all_bind, Draw.All, logOf, true_and]
  exact (OT.accepted.correct p) q

end Study.SEAF.Messages
