import Slice
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

variable {I : Type} [DecidableEq I] (N : Net I) (f : Act J → I)
    (inj : Function.Injective f)

def fits := ∀ a b, N.d (f a) (f b) = contract e a b
def beforePort (u v : I) := N.d u v=0 ∧ N.d v u=1
def criteria :=
   beforePort N (f .post) (f .back) ∧
   (∀ i, beforePort N (f (.input i)) (f .post)) ∧
   (∀ i k, i≠k → 0<N.d (f (.input i)) (f (.input k))) ∧
   ∀ i, e i=true ↔ N.d (f .back) (f (.input i))=2

omit [DecidableEq I] in
theorem test : fits e N f ↔ criteria e N f := by
  constructor
  · intro h
    refine ⟨⟨h .post .back,h .back .post⟩,
      fun i=>⟨h (.input i) .post,h .post (.input i)⟩,?_,?_⟩
    · intro i k ne
      rw [h]
      simp [contract,ne]
    · intro i; rw [h]; cases a : e i <;> simp [contract,a]
  · rintro ⟨⟨fb,bf⟩,pre,anti,rel⟩ a b
    have ib (i : J) : N.d (f (.input i)) (f .back)=0 := by
      have x:=N.tri (f (.input i)) (f .post) (f .back)
      have y:=(pre i).1
      have u:=N.pos (f (.input i)) (f .back)
      omega
    cases a <;> cases b
    · next i k =>
      by_cases p : i=k
      · simp [p,N.zero,contract]
      have lo:=anti i k p
      have hi:=N.tri (f (.input i)) (f .post) (f (.input k))
      have u:=(pre i).1
      have v:=(pre k).2
      simp [contract,p]
      omega
    · exact (pre _).1
    · exact ib _
    · exact (pre _).2
    · exact N.zero _
    · exact fb
    · next i =>
      have ne : f (.input i) ≠ f .back := by
        intro q
        have y:=(pre i).1
        rw [q] at y
        omega
      have p:=N.live _ _ ne
      have r:=ib i
      have u:=N.tri (f .back) (f .post) (f (.input i))
      have t:=(pre i).2
      have a:=rel i
      simp [contract]; split <;> grind
    · exact bf
    · exact N.zero _

include inj in
theorem classify (l : List J) (al : ∀ i, i ∈ l) :
    (∀ z, (∃ y, N.Walk (fun _ => 0) y ∧ y ∘ f=z) ↔
      (net e l al).Walk (fun _ => 0) z) ↔ criteria e N f :=
  (N.factor f inj (net e l al)).trans (test e N f)

omit [DecidableEq I] in
theorem projected_perm (h : fits e N f) (ix : Function.Injective f)
    {x : Counts I} (v : N.valid x) (a : Act J) :
    N.projected (image f) x (f a) ↔ WM.Enabled e (unpack (x ∘ f)) a := by
  have w : potential e (x ∘ f) := by
    intro i j; rw [←h];exact v _ _
  rw [←permission e w]
  constructor
  · intro p b ne
    rw [←h]
    exact p _ ⟨_,rfl⟩ (fun z => ne (ix z))
  · rintro p i ⟨b,rfl⟩ g
    rw [h]
    exact p _ (fun z=>g (congrArg f z))

/-- An observer of the projected protocol from the full marked graph.
    The update realizes the least possible hidden progress. -/
def observer (ix : Function.Injective f) (h : fits e N f) :
    WM.Machine e (Counts I) where
  live s x := N.valid x ∧ unpack (x ∘ f)=s
  root := fun _=>0
  init := ⟨fun _ _ => by simpa using N.pos _ _,by simp [unpack,WM.empty,WM.free]⟩
  valid := by
    rintro s x ⟨v,rfl⟩
    apply valid e
    intro a b; rw [←h];exact v _ _
  allow x a := N.projected (image f) x (f a)
  correct := by
    rintro s x ⟨v,rfl⟩ a
    exact projected_perm e N f h ix v a
  update x a := step (N.liftStep x (f a)) (f a)
  move := by
    rintro s x a ⟨v,rfl⟩ g
    have p:=(projected_perm e N f h ix v a).mpr g
    have t : potential e (x ∘ f) := by
      intro i j;rw [←h];exact v _ _
    exact ⟨(N.step_valid (N.lift_valid v _)).mpr (N.lift_ready _ _),by
      rw [N.sub_step f ix p]
      exact advance e t ((permission e t a).mpr g)⟩

include inj in
theorem ready_now (h : fits e N f) (a : Act J) :
    (∀ x, N.Walk (fun _=>0) x →
      (WM.Enabled e (unpack (x ∘ f)) a ↔ N.ready x (f a))) ↔
      ∀ i, N.cover i (f a) → image f i := by
  rw [←N.instantaneous]
  have z (x : Counts I) (w : N.Walk (fun _ => 0) x) :=
    projected_perm e N f h inj (N.walk_valid w (fun u v=>by simpa using N.pos u v)) a
  exact ⟨fun g _ w=>(z _ w).trans (g _ w),fun g _ w=>(z _ w).symm.trans (g _ w)⟩

end WM.Slice
#print axioms WM.Slice.test
#print axioms WM.Slice.classify
#print axioms WM.Slice.projected_perm
#print axioms WM.Slice.ready_now

