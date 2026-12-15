import MpcUC.Papers

/-!
Two private submissions for each staged operator. A request is accepted
exactly when the two ordered submissions are its local encodings. This
includes agreement on public parameters, input bounds and width conditions.
The server reveals whether decoding succeeded on a start attempt.
-/
set_option autoImplicit false

namespace PortUC.Bridge

/-- A decoder with both completeness and soundness for private inputs. -/
structure Inputs (A Q : Type) where
  localInput : Bool → Q → A
  decode : A → A → Option Q
  exact_input : ∀ x y q, decode x y = some q ↔
    x = localInput false q ∧ y = localInput true q

variable {A Q : Type}

theorem Inputs.roundtrip (c : Inputs A Q) (q : Q) :
    c.decode (c.localInput false q) (c.localInput true q) = some q :=
  (c.exact_input _ _ _).mpr ⟨rfl,rfl⟩

def pair {A : Type} (x y : A) : Option (A × A) := some (x,y)

def Inputs.pair (A : Type) : Inputs A (A × A) where
  localInput p q := if p then q.2 else q.1
  decode := Bridge.pair
  exact_input := by rintro x y ⟨a,b⟩; simp [Bridge.pair]

end PortUC.Bridge

namespace Study
open PortUC.Bridge

namespace SEAF.Request

abbrev Input := Nat × Word

def localInput (p : Bool) (q : Request) : Input := (q.H, atParty p (q.a,q.b))

def decode (x y : Input) : Option Request :=
  if h : x.1 = y.1 ∧ x.2.y < x.1 ∧ y.2.y < x.1 then
    some ⟨x.1, x.2, y.2, h.2.1, h.2.2⟩
  else none

theorem decode_localInput (q : Request) :
    decode (localInput false q) (localInput true q) = some q := by
  exact dite_eq_left ⟨rfl,q.ha,q.hb⟩

def inputs : Inputs Input Request where
  localInput := localInput
  decode := decode
  exact_input := by
    intro x y q
    constructor
    · unfold decode
      split
      · rename_i h
        rintro e
        cases Option.some.inj e
        exact ⟨rfl, Prod.ext h.1.symm rfl⟩
      · simp
    · rintro ⟨rfl,rfl⟩
      exact decode_localInput q

end SEAF.Request

namespace GEO.Request

abbrev localInput := Algorithm1.localInput

def decode (x y : StartLeak) : Option Request :=
  if h : (x.H = y.H ∧ x.B = y.B) ∧ (0 < x.B ∧ x.B ≤ x.H) ∧
      (0 ≤ x.input ∧ x.input < 2 * x.H) ∧ (0 ≤ y.input ∧ y.input < 2 * x.H) ∧
      (-x.B ≤ signed x.H x.input y.input ∧ signed x.H x.input y.input < x.B) then
    some ⟨x.H, x.B, x.input, y.input, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else none

theorem decode_localInput (q : Request) :
    decode (localInput false q) (localInput true q) = some q := by
  exact dite_eq_left ⟨⟨rfl,rfl⟩,q.hB,q.ha,q.hb,q.hx⟩

def inputs : Inputs StartLeak Request where
  localInput := localInput
  decode := decode
  exact_input := by
    rintro ⟨H,B,a⟩ ⟨K,D,b⟩ q
    constructor
    · unfold decode
      split
      · rename_i h
        rintro e
        cases Option.some.inj e
        rcases h.1 with ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩
      · simp
    · rintro ⟨e,f⟩
      rw [e,f]
      exact decode_localInput q

end GEO.Request

namespace GEO.Lift.Wide

def decode (x y : StartLeak) : Option Wide :=
  (Request.decode x y).bind fun q =>
    if h : 4 * q.B ∣ 2 * q.H then some ⟨q,h⟩ else none

theorem decode_localInput (q : Wide) :
    decode (localInput false q) (localInput true q) = some q := by
  change decode (Request.localInput false q.toRequest) (Request.localInput true q.toRequest) = _
  rw [decode, Request.decode_localInput, Option.bind_some]
  exact dite_eq_left q.divides

def inputs : Inputs StartLeak Wide where
  localInput := localInput
  decode := decode
  exact_input := by
    intro x y q
    constructor
    · rw [decode, Option.bind_eq_some_iff]
      rintro ⟨v,h,e⟩
      split at e
      · cases Option.some.inj e
        exact (Request.inputs.exact_input x y v).mp h
      · contradiction
    · rintro ⟨rfl,rfl⟩
      exact decode_localInput q

end GEO.Lift.Wide

namespace GEO.Division.Request

variable {w k : Nat}

private def base (i : Input) : StartLeak := ⟨i.H,i.B,i.x⟩

def decode (w k : Nat) (x y : Input) : Option (Request w k) :=
  (GEO.Request.decode (base x) (base y)).bind fun q =>
    if h : x.d = y.d ∧ q.H = (2:Int)^w ∧ 0 < x.d ∧ x.d ≤ (2:Int)^k then
      some ⟨q, h.2.1, x.d, h.2.2.1, h.2.2.2⟩
    else none

theorem decode_localInput (q : Request w k) :
    decode w k (localInput false q) (localInput true q) = some q := by
  have h : GEO.Request.decode (base (localInput false q)) (base (localInput true q)) =
      some q.toRequest := GEO.Request.decode_localInput _
  rw [decode, h, Option.bind_some]
  exact dite_eq_left ⟨rfl,q.hw,q.hd,q.fit⟩

def inputs (w k : Nat) : Inputs Input (Request w k) where
  localInput := localInput
  decode := decode w k
  exact_input := by
    rintro ⟨H,B,d,a⟩ ⟨K,D,t,b⟩ q
    constructor
    · rw [decode, Option.bind_eq_some_iff]
      rintro ⟨v,h,e⟩
      split at e
      · rename_i hd
        cases Option.some.inj e
        obtain ⟨l,r⟩ := (GEO.Request.inputs.exact_input _ _ _).mp h
        simp only [base, GEO.Request.inputs, GEO.Request.localInput, Algorithm1.localInput,
          atParty, Bool.false_eq_true, ↓reduceIte, StartLeak.mk.injEq] at l r
        simp only [localInput, atParty, Bool.false_eq_true, ↓reduceIte, Input.mk.injEq]
        exact ⟨⟨l.1,l.2.1,True.intro,l.2.2⟩,⟨r.1,r.2.1,hd.1.symm,r.2.2⟩⟩
      · contradiction
    · rintro ⟨e,f⟩
      rw [e,f]
      exact decode_localInput q

end GEO.Division.Request

namespace GEO.RangeExp.Request

variable {l f : Nat}

def localInput (p : Bool) (q : Request l f) := atParty p q.x

def decode (l f : Nat) (x y : BitVec l) : Option (Request l f) :=
  if h : f+4 ≤ l ∧ 0 ≤ (x+y).toInt then some ⟨(x,y),h.1,h.2⟩ else none

theorem decode_localInput (q : Request l f) :
    decode l f (localInput false q) (localInput true q) = some q := by
  exact dite_eq_left ⟨q.width,q.hx⟩

def inputs (l f : Nat) : Inputs (BitVec l) (Request l f) where
  localInput := localInput
  decode := decode l f
  exact_input := by
    intro x y q
    constructor
    · unfold decode
      split
      · rintro e
        cases Option.some.inj e
        exact ⟨rfl,rfl⟩
      · simp
    · rintro ⟨rfl,rfl⟩
      exact decode_localInput q

end GEO.RangeExp.Request
end Study
