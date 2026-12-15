import MpcUC.Upstream.Run

/-!
The completed outputs of a staged protocol are characterized directly
by the support of the Frontier execution. Each valid pair of inputs has
a completed output. Every such output satisfies the local specification.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged
variable {A B Q E T I J : Type} {i : Inputs A Q}
  {spec : Spec Q (B × B) I J} {P : Bool → Port Q (B × B) E T}
  {κ : Nat} {p : Bool} {q : Q} {o : B × B}

def Returns (i : Inputs A Q) (P : Bool → Port Q (B × B) E T)
    (κ : Nat) (p : Bool) (q : Q) (o : B × B) : Prop :=
  success o ∈ (((server i.decode P).protocol κ ∅).run
    (client p (i.localInput false q) (i.localInput true q))).eval.support

theorem returns_exists (i : Inputs A Q) (c : Certified spec P) (κ : Nat) (p : Bool) (q : Q) :
    ∃ o, Returns i P κ p q o := by
  obtain ⟨z,hz⟩ := (((server i.decode P).protocol κ ∅).run
    (client p (i.localInput false q) (i.localInput true q))).eval.support_nonempty
  obtain ⟨o,rfl,_⟩ := run_correct i c κ p q hz
  exact ⟨o,hz⟩

theorem Returns.post (h : Returns i P κ p q o) (c : Certified spec P) :
    spec.post q o := by
  obtain ⟨v,hv,ok⟩ := run_correct i c κ p q (z := success o) h
  have eq : o = v := by simpa [success, Prod.ext_iff] using hv
  exact eq.symm ▸ ok

end PortUC.Bridge.Staged
