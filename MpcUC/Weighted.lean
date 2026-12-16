import MpcUC.Authoring

/-!
# Weighted sums of independently masked subcalls

Both subcalls receive party-local inputs. Each returns a fresh additive
sharing and a local transcript. For public k, the parties form x + k*y
on shares. Given *only* the local combined share at completion, we sample
the local y share, recover the local x share and simulate both subcalls.
Since x has coefficient one, recovery only needs subtraction. No inverse
of k is used.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged

open Contract (own)

structure WordGate (A : Type) (w : Nat) where
  View : Type
  value : A × A → BitVec w
  run : Bool → A × A → Draw ((BitVec w × BitVec w) × View)
  sim : Bool → A → Draw (BitVec w → View)
  law : ∀ p q (f : (BitVec w × BitVec w) × View → Rat),
    (run p q).expect f = (uniform w).expect fun m =>
      let o := (m, value q - m)
      (sim p (own p q)).expect fun g => f (o,g (own p o))

namespace WordGate
variable {A : Type} {w : Nat}
abbrev Pair (w : Nat) := BitVec w × BitVec w

def addScaled (k : BitVec w) (x y : Pair w) : Pair w :=
  (x.1 + k * y.1, x.2 + k * y.2)

theorem reconstruct (k : BitVec w) (x y : Pair w) :
    (addScaled k x y).1 + (addScaled k x y).2 = (x.1+x.2) + k * (y.1+y.2) := by
  simp only [addScaled, BitVec.mul_add]
  grind

private theorem own_mask (p : Bool) (t : BitVec w) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (own p (r,t-r))) = (uniform w).expect f := by
  cases p
  · rfl
  · exact uniform_sub t f

private theorem shifted (p : Bool) (k t x : BitVec w) (v : Pair w) :
    let u := (x,t-x)
    own p (addScaled k u v) - k * own p v = own p u := by
  cases p <;> exact BitVec.add_sub_cancel _ _

/-- Independent calls are sampled in the order y, x. The complete records
are grouped at the outer finish. The two callers may share input data. -/
def weighted (a b : WordGate A w) (k : BitVec w) : WordGate A w where
  View := a.View × b.View
  value q := a.value q + k * b.value q
  run p q :=
    (b.run p q).bind fun y =>
      (a.run p q).bind fun x => .pure (addScaled k x.1 y.1,x.2,y.2)
  sim p i :=
    (uniform w).bind fun v =>
      (b.sim p i).bind fun h =>
        (a.sim p i).bind fun g => .pure (fun o => (g (o - k*v), h v))
  law := by
    intro p q f
    let i := own p q
    let t := a.value q + k * b.value q
    let score (v m : BitVec w) :=
      let z := (m,t-m)
      (b.sim p i).expect fun h => (a.sim p i).expect fun g =>
        f (z,g (own p z - k*v),h v)
    simp only [Draw.expect_bind, Draw.expect]
    rw [b.law p q]
    refine Eq.trans ?_ ((own_mask p (b.value q) (fun v => (uniform w).expect (score v))).trans
      (Draw.exchange (uniform w) (uniform w) score))
    apply Draw.congr
    intro r
    let v := (r,b.value q - r)
    unfold score
    rw [Draw.exchange (uniform w) (b.sim p i)]
    apply Draw.congr
    intro h
    rw [a.law p q, ← uniform_add (k*r) (fun m =>
      (a.sim p i).expect fun g => f ((m,t-m), g (own p (m,t-m) - k*own p v), h (own p v)))]
    apply Draw.congr
    intro m
    have e : addScaled k (m,a.value q - m) v = (m + k*r,t-(m+k*r)) := by
      refine Prod.ext rfl ?_
      change a.value q - m + k * (b.value q - r) = a.value q + k * b.value q - (m+k*r)
      rw [BitVec.mul_sub]
      grind
    rw [← e, shifted p k (a.value q) m v]

/-- Choose the independent ideal function explicitly so the security
statement remains readable even for large circuits. -/
def contract (value : A × A → BitVec w) : Contract A (A × A) (BitVec w) where
  inputs := Inputs.pair A
  sample q := (uniform w).bind fun m => .pure (m,value q - m)
  post q o := o.1 + o.2 = value q
  sound := by
    intro q
    simp only [Draw.all_bind, Draw.All]
    generalize uniform w = d
    induction d with
    | pure m => exact (BitVec.add_comm m _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

def real (a : WordGate A w) (p : Bool) : Port (A × A) (Pair w) A a.View := fun q =>
  (a.run p q).bind fun z => .pure (z.1,own p q,z.2)

def plan (a : WordGate A w) (p : Bool) (i : A) : Draw (A × (BitVec w → a.View)) :=
  (a.sim p i).bind fun g => .pure (i,g)

theorem joint (a : WordGate A w) (target : A × A → BitVec w)
    (eq : ∀ q, a.value q = target q) :
    (contract target).Matches a.real a.plan := by
  intro p q f
  simp only [contract, real, plan, Draw.expect_bind, Draw.expect]
  rw [a.law, eq]
  rfl

end WordGate
end PortUC.Bridge.Staged
