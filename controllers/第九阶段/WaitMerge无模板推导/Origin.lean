import Genuine
import Rotate
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

variable {I : Type} [DecidableEq I] (N : Net I) (f : Act J → I)
    (inj : Function.Injective f)

def basis :=
  (∀ i, N.cover (f (.input i)) (f .post)) ∧
  (∀ k, N.cover k (f .post) → image f k)

def release (i : J) : Bool := decide (N.d (f .back) (f (.input i)) = 2)

include inj in
theorem fixed :
    (fits e N f ∧ current e N f .post) ↔
      basis N f ∧ N.one (f .post) ∧ beforePort N (f .post) (f .back) ∧
      (∀ i, N.d (f (.input i)) (f .post)=0) ∧ e=release N f := by
  constructor
  · rintro ⟨h,w⟩
    have q:=(test e N f).mp h
    refine ⟨⟨fun i=>(identity e N f inj h w _).mpr (.inl ⟨i,rfl⟩),
          (ready_now e N f inj h _).mp w⟩, unit e N f inj h w, q.1,
          fun i=>(q.2.1 i).1,?_⟩
    funext i
    simp [release,←q.2.2.2]
  · rintro ⟨a,u,r,p,rfl⟩
    have h : fits (release N f) N f := by
      rw [test]
      refine ⟨r,?_,?_,?_⟩
      · intro i
        have t:=u _ (a.1 i)
        have l:=p i
        exact ⟨l,by omega⟩
      · intro i k ik
        have ne : f (.input i) ≠ f (.input k) := by
          intro q
          exact ik (by simpa using inj q)
        have strict:=(a.1 i).2 _ (Ne.symm ne) (a.1 k).1
        rw [p i,p k] at strict
        omega
      · intro i; simp [release]
    exact ⟨h,(ready_now _ N f inj h _).mpr a.2⟩

omit [DecidableEq I] [DecidableEq J] in
theorem same_basis {x : Counts I} (v : N.valid x) :
    basis (N.rebase x v) f ↔ basis N f := by
  simp only [basis,N.arcs_same]

def somewhere :=
  ∃ x, N.Walk (fun _=>0) x ∧ ∃ v : N.valid x, ∃ e : J → Bool,
    fits e (N.rebase x v) f ∧ current e (N.rebase x v) f .post

include inj in
theorem rotate :
    somewhere N f ↔ basis N f ∧ N.one (f .post) ∧ N.cap (f .back) (f .post)=1 := by
  constructor
  · rintro ⟨x,_,v,e,h,q⟩
    obtain ⟨a,u,⟨s,t⟩,_⟩:=(fixed e _ f inj).mp ⟨h,q⟩
    refine ⟨(same_basis N f v).mp a,(N.one_same v _).mp u,?_⟩
    rw [←N.cap_same v]
    unfold cap
    rw [s,t]
    decide
  · rintro ⟨a,u,q⟩
    obtain ⟨x,w,v,s,t,k⟩:=N.choose_return q
    refine ⟨_,w,v,release (N.rebase x v) f,(fixed _ _ f inj).mpr ?_⟩
    refine ⟨(same_basis N f v).mpr a,(N.one_same v _).mpr u,⟨s,t⟩,?_,rfl⟩
    intro i
    exact k _ (a.1 i) (fun eq=>by cases inj eq)

include inj in
/-- Once the return candidate and the incoming cover set are fixed, a
    possibly signed Muller update on raw phases is equivalent to a reachable
    alignment with a projected WaitMerge whose posting test is exact now. -/
theorem classification (a : basis N f) (b : N.cap (f .back) (f .post)=1) :
    somewhere N f ↔
    ∃ (read : I → Prop) (sign : I → Int), ∀ x, N.Walk (fun _=>0) x →
      (N.ready x (f .post) ↔ ∀ i, read i → (x (f .post)-x i)%2=sign i) := by
  rw [N.classification,rotate N f inj]
  exact ⟨fun h=>h.2.1,fun h=>⟨a,h,b⟩⟩

include inj in
theorem distinct_origin (h : fits e N f) (q : current e N f .post)
    (e' : J → Bool) (g : fits e' N f) (u : current e' N f .post) : e=e' :=
  ((fixed e N f inj).mp ⟨h,q⟩).2.2.2.2.trans
    ((fixed e' N f inj).mp ⟨g,u⟩).2.2.2.2.symm

end WM.Slice
#print axioms WM.Slice.fixed
#print axioms WM.Slice.rotate
#print axioms WM.Slice.classification
#print axioms WM.Slice.distinct_origin

