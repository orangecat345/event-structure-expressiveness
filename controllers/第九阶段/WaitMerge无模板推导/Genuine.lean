import Site
import VisibleArc
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

variable {I : Type} [DecidableEq I] (N : Net I) (f : Act J → I)
    (inj : Function.Injective f)

def current (a : Act J) :=
  ∀ x, N.Walk (fun _=>0) x →
    (WM.Enabled e (unpack (x ∘ f)) a ↔ N.ready x (f a))

def direct (a b : Act J) :=
  a ≠ b ∧ ∀ k, k ≠ a → k ≠ b → contract e a b < contract e a k + contract e k b

theorem post_inputs (i : J) : direct e (.input i) .post := by
  refine ⟨by simp,?_⟩
  intro k g z
  cases k with
  | input u =>
    have ne : i≠u := by intro q; subst u; contradiction
    simp [contract,ne]
  | back => simp [contract]
  | post => contradiction

theorem post_ack : direct e .back .post ↔ ∀ i, e i=true := by
  constructor
  · intro u i
    have t:=u.2 (.input i) (by simp) (by simp)
    simp [contract] at t
    split at t <;> grind
  · intro h
    refine ⟨by simp,?_⟩
    intro a ab af
    cases a <;> simp_all [contract]

include inj
theorem inside (h : fits e N f) {b : Act J} (now : current e N f b)
    (a : Act J) : N.cover (f a) (f b) ↔ direct e a b := by
  have all:=(ready_now e N f inj h b).mp now
  by_cases ab : a=b
  · subst a; simp [cover,direct]
  have ne : f a≠f b:=fun t=>ab (inj t)
  rw [N.saturated all ne]
  constructor
  · intro w
    refine ⟨ab,fun k ka kb => ?_⟩
    rw [←h,←h,←h]
    exact w _ ⟨k,rfl⟩ (fun t=>ka (inj t)) (fun t=>kb (inj t))
  · rintro c i ⟨k,rfl⟩ ka kb
    rw [h,h,h]
    exact c.2 k (fun t=>ka (congrArg f t)) (fun t=>kb (congrArg f t))

/-- Global readiness determines exactly the registration columns.
    Among these local identities only a direct acknowledgment can have
    initial difference one into the published event. -/
theorem identity (h : fits e N f) (now : current e N f .post) (k : I) :
    N.cover k (f .post) ↔ (∃ i, f (.input i)=k) ∨
      (f .back=k ∧ ∀ i, e i=true) := by
  constructor
  · intro c
    obtain ⟨a,rfl⟩:=(ready_now e N f inj h .post).mp now k c
    cases a with
    | input i => exact .inl ⟨_,rfl⟩
    | post => exact False.elim (c.1 rfl)
    | back => exact .inr ⟨rfl,(post_ack e).mp ((inside e N f inj h now _).mp c)⟩
  · rintro (⟨i,rfl⟩|⟨rfl,g⟩)
    · exact (inside e N f inj h now _).mpr (post_inputs e i)
    · exact (inside e N f inj h now _).mpr ((post_ack e).mpr g)

theorem unit (h : fits e N f) (now : current e N f .post) :
    N.one (f .post) := by
  intro i c
  rcases (identity e N f inj h now i).mp c with ⟨k,rfl⟩ | ⟨rfl,_⟩ <;>
    rw [h,h] <;> simp [contract]

/-- All action tests at once are local only for the entire component.
    If a specific outside vertex were missing, its last hop into the
    image set would give a cover edge crossing the cut. -/
theorem missing {i : I} (out : ¬image f i) (h : fits e N f) :
    ∃ a, ¬current e N f a := by
  apply Classical.byContradiction
  intro all
  let y:=N.d i
  have one (a : Act J) : N.before y i (f a) :=
    ⟨fun t => out ⟨a,t.symm⟩,by simp [y,N.zero]⟩
  have v:=N.upper_valid i
  obtain ⟨j,_,⟨a,eq⟩,minimal'⟩:=minimal N.names (image f) (N.before y)
    (N.before_trans v) (fun _ g=>g.1 rfl)
    ⟨f .post,N.all _,.post,rfl⟩
  subst j
  obtain ⟨k,c,via⟩:=N.last_arc (one a).1
  have z : current e N f a := Classical.byContradiction (fun m => all ⟨a,m⟩)
  have u:=(ready_now e N f inj h a).mp z k c
  exact minimal' k (N.all k) u (N.forward v (one a) via c.1)

end WM.Slice
#print axioms WM.Slice.post_inputs
#print axioms WM.Slice.post_ack
#print axioms WM.Slice.inside
#print axioms WM.Slice.identity
#print axioms WM.Slice.unit
#print axioms WM.Slice.missing

