import MpcUC.Operator
import MpcUC.Timed
import MpcUC.SeafOT
import MpcUC.GeoOT

/-!
Two fixed specifications, each with two verified implementations.
Only the second subcall is expanded into the ideal-OT hybrid. The
comparison service remains ideal. The disclosure schedule is unchanged.
-/
set_option autoImplicit false
namespace Study
open PortUC

namespace SEAF

def post (q : Request) (o : Outputs) : Prop :=
  (o.1.1 ^^ o.2.1, o.1.2 ^^ o.2.2) = expected q.H q.a q.b

private def split (q : Request) (m : Bits) : Outputs :=
  let f := expected q.H q.a q.b
  (m, (f.1 ^^ m.1, f.2 ^^ m.2))

def sample (q : Request) : Draw Outputs :=
  .coin (.coin (.pure (split q (false, false))) (.pure (split q (false, true))))
        (.coin (.pure (split q (true, false))) (.pure (split q (true, true))))

theorem sample_ok (q : Request) : (sample q).All (post q) := by
  have h (m : Bits) : post q (split q m) := by
    simp only [post, split]
    generalize expected q.H q.a q.b = v
    obtain ⟨x, y⟩ := v
    obtain ⟨u, w⟩ := m
    cases x <;> cases y <;> cases u <;> cases w <;> rfl
  exact ⟨⟨h _, h _⟩, ⟨h _, h _⟩⟩

def spec : Spec Request Outputs StartLeak Bool :=
  Spec.ofShares sample post sample_ok
    (fun p q => (q.H, atParty p (q.a, q.b))) (fun p o => atParty p o)
    (fun _ w b => (⟨w.1, w.2, b.1⟩, b.2))

theorem spec_eq (p : Bool) : spec.ideal p = stagedIdeal p := rfl

theorem base : Certified spec realPort := ⟨staged⟩

def OT.service (p : Bool) := chain (F p) andRequests (OT.port p)

theorem OT.accepted : Certified spec OT.service :=
  ⟨fun p => replace_staged p (LocalLaw.identity (F p)) (OT.certified p)⟩

end SEAF

namespace GEO

def post (q : Request) (o : Outputs) : Prop :=
  ((o.1 + o.2).toNat : Int) = mw q.H q.a q.b

private def split (q : Request) (m : BitVec 2) : Outputs :=
  (m, BitVec.ofInt 2 (mw q.H q.a q.b) - m)

def sample (q : Request) : Draw Outputs :=
  .coin (.coin (.pure (split q 0)) (.pure (split q 1)))
        (.coin (.pure (split q 2)) (.pure (split q 3)))

theorem sample_ok (q : Request) : (sample q).All (post q) := by
  have h (m : BitVec 2) : post q (split q m) := by
    simp only [post, split]
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
    unfold mw
    split <;> split <;> rfl
  exact ⟨⟨h _, h _⟩, ⟨h _, h _⟩⟩

def spec : Spec Request Outputs StartLeak (BitVec 2) :=
  Spec.ofShares sample post sample_ok
    (fun p q => (q.H, q.B, atParty p (q.a, q.b))) (fun p o => atParty p o)
    (fun _ w b => (⟨w.1, w.2.1, w.2.2⟩, b))

theorem spec_eq (p : Bool) : spec.ideal p = stagedIdeal p := rfl

theorem base : Certified spec realPort := ⟨staged⟩

def OT.service (p : Bool) := chain (F p) wire (OT.port p)

theorem OT.accepted : Certified spec OT.service :=
  ⟨fun p => replace_staged p (LocalLaw.identity (F p)) (OT.certified p)⟩

end GEO
end Study
