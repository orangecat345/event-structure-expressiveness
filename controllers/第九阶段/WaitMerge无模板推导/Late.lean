import Origin
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

variable {I : Type} [DecidableEq I] (N : Net I) (f : Act J → I)
    (inj : Function.Injective f)

def late (j b i : I) :=
  N.cover i j ∧ N.via j b i

omit [DecidableEq I] in
theorem late_same {x : Counts I} (v : N.valid x) (j b i : I) :
    late (N.rebase x v) j b i ↔ late N j b i := by
  unfold late
  rw [N.arcs_same]
  apply and_congr_right'
  simp only [via,rebase]
  omega

include inj in
theorem paid (h : fits e N f) (now : current e N f .post) (i : J) :
    e i=false ↔ late N (f .post) (f .back) (f (.input i)) := by
  have u := (identity e N f inj h now _).mpr (.inl ⟨i,rfl⟩)
  unfold late via
  rw [h,h,h]
  cases a : e i <;> simp [contract,u,a]

include inj in
theorem intrinsic {x : Counts I} (v : N.valid x) (h : fits e (N.rebase x v) f)
    (now : current e (N.rebase x v) f .post) (i : J) :
    e i=false ↔ late N (f .post) (f .back) (f (.input i)) :=
  (paid e _ f inj h now i).trans (late_same N v _ _ _)

omit [DecidableEq I] in
theorem nonempty {j b : I} (bj : b≠j) :
    ∃ i, late N j b i := N.last_arc bj

omit [DecidableEq I] in
theorem reflex {j b i : I} (c : N.cover b j) :
    late N j b i ↔ i=b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro q
    exact (Int.ne_of_lt (c.2 i q h.1.1)) h.2
  · intro e
    subst i;exact ⟨c,by simp [via,N.zero]⟩

omit [DecidableEq I] in
theorem uncovered {A : I → Prop} {j b : I} (sub : ∀ i, A i → i≠j → N.cover i j) :
    N.miss A j b ↔ b≠j ∧ ∀ i, A i → ¬late N j b i := by
  constructor
  · exact fun m=>⟨m.1,fun i w g=>m.2 i w g.1.1 g.2⟩
  · exact fun g=>⟨g.1,fun i w ij h=>g.2 i w ⟨sub i w ij,h⟩⟩

include inj in
/-- At a visible post, not seeing any of the late inputs of a return
    candidate is exactly what makes the latter a possible hidden blocker. -/
theorem external {x : Counts I} (v : N.valid x) (h : fits e (N.rebase x v) f)
    (now : current e (N.rebase x v) f .post) (take : J → Prop) :
    N.miss (fun k => k=f .post ∨ ∃ i, take i ∧ f (.input i)=k)
      (f .post) (f .back) ↔ ∀ i, take i → e i=true := by
  have a:=(same_basis N f v).mp ((fixed e _ f inj).mp ⟨h,now⟩).1
  have b : f .back≠f .post:=fun d => by cases inj d
  have z : ∀ k, (k=f .post ∨ ∃ i, take i ∧ f (.input i)=k) →
      k≠f .post → N.cover k (f .post) := by
    rintro _ (u|⟨i,_,rfl⟩) ne
    · contradiction
    · exact a.1 i
  rw [uncovered N z]
  constructor
  · intro t i hi
    have r:=t.2 _ (.inr ⟨i,hi,rfl⟩)
    rw [←intrinsic e N f inj v h now] at r
    cases u : e i <;> simp_all
  · intro r
    refine ⟨b,?_⟩
    rintro _ (rfl|⟨i,hi,rfl⟩) g
    · exact g.1.1 rfl
    have p:=(intrinsic e N f inj v h now i).mpr g
    simp [r i hi] at p

end WM.Slice
#print axioms WM.Slice.late_same
#print axioms WM.Slice.paid
#print axioms WM.Slice.intrinsic
#print axioms WM.Slice.nonempty
#print axioms WM.Slice.reflex
#print axioms WM.Slice.uncovered
#print axioms WM.Slice.external

