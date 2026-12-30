import ReadThree
namespace Spectrum.History.Commands
open scoped Classical
namespace Inquiry
set_option maxHeartbeats 750000

variable {I : Type} {p q s : I → I → Prop} {X Y Z B : I → Prop} {x y z : I}

variable {G H F K : (I → Prop) → Prop}

def drop (X : I → Prop) (x z : I) := X z ∧ z≠x
def infSet (X Y : I → Prop) (z : I) := X z ∧ Y z
def supSet (X Y : I → Prop) (z : I) := X z ∨ Y z

structure Family (H : (I → Prop) → Prop) : Prop where
  inf : ∀ ⦃X Y⦄,H X→H Y→H (infSet X Y)
  sup : ∀ ⦃X Y⦄,H X→H Y→H (supSet X Y)

theorem compatible : Family (ideal p) := by
  exact ⟨fun _ _ a b _ _ t r=>⟨a t.1 r,b t.2 r⟩,
    fun _ _ a b _ _ t r=>t.imp (fun s=>a s r) (fun s=>b s r)⟩

/-- The first batch contains the co-singletons, and no two unqueried
    sets differ in just one coordinate. -/
structure Screen (F : (I → Prop) → Prop) : Prop where
  co : ∀ j,F (without j)
  del : ∀ ⦃X : I → Prop⦄ ⦃j⦄, ¬F X → X j → F (drop X j)
  add : ∀ ⦃X : I → Prop⦄ ⦃j⦄, ¬F X → ¬X j → F (insert X j)

/-- G is any meet/join closed common lower approximation containing
    the positive observations, for instance their generated closure. -/
structure Fits (F G H : (I → Prop) → Prop) : Prop where
  bound : ∀ ⦃X⦄, G X → H X
  first : ∀ ⦃X⦄, F X → H X → G X
  closed : Family H

def low (G : (I → Prop) → Prop) (X : I → Prop) :=
  G X ∧ ∀ ⦃i j⦄, ¬X i → ¬X j → G (insert X i) → G (insert X j) → i=j

def second (G : (I → Prop) → Prop) (X : I → Prop) :=
  (∀ ⦃i⦄, X i → ¬G (without i)) ∨
  ∃ i, X i ∧ G (without i) ∧ (∀ ⦃j⦄, X j → G (without j) → j=i) ∧ low G (drop X i)

theorem union2 (ne : x≠y) : supSet (drop X x) (drop X y) = X := by
  funext j;apply propext
  unfold drop supSet;grind

theorem meet2 (ne : x≠y) : infSet (insert X x) (insert X y) = X := by
  funext j;apply propext
  unfold infSet insert;grind

theorem active (f : Screen F) (k : Family G) (fit : Fits F G H)
    (u : ¬F X) (b : ¬G X) (t : H X) : second G X := by
  by_cases yes : ∃ i, X i ∧ G (without i)
  · obtain ⟨i,x,w⟩:=yes
    have base : G (drop X i) := fit.first (f.del u x) (fit.closed.inf t (fit.bound w))
    have reach : ∀ j, ¬drop X i j → G (insert (drop X i) j) → G (insert X j) := by
      intro j a v
      have e : supSet X (insert (drop X i) j) = insert X j := by
        funext z;apply propext;unfold drop supSet insert;grind
      have n : ¬X j := by
        intro m
        have h : j=i := Classical.byContradiction fun r=>a ⟨m,r⟩
        subst j
        have y : insert (drop X i) i=X := by
          funext z;apply propext;unfold drop insert;grind
        exact b (y ▸ v)
      exact fit.first (f.add u n) (e ▸ fit.closed.sup t (fit.bound v))
    refine .inr ⟨i,x,w,?_,base,?_⟩
    · intro j m g
      have d : G (drop X j) := fit.first (f.del u m) (fit.closed.inf t (fit.bound g))
      exact Classical.byContradiction fun ne=>b (union2 (X:=X) ne ▸ k.sup d base)
    · intro j l a c d g
      exact Classical.byContradiction fun ne=>
        b (meet2 (X:=X) ne ▸ k.inf (reach j a d) (reach l c g))
  · exact .inl fun i m z=> yes ⟨i,m,z⟩

theorem complete2 (f : Screen F) (k : Family G) (a : Fits F G H) (b : Fits F G K)
    (agree : ∀ X,¬F X→¬G X→second G X→(H X↔K X)) : H=K := by
  funext T
  apply propext
  by_cases z : G T
  · exact iff_of_true (a.bound z) (b.bound z)
  by_cases t : F T
  · exact iff_of_false (fun r=>z (a.first t r)) (fun r=>z (b.first t r))
  exact ⟨fun r=>(agree T t z (active f k a t z r)).mp r,
    fun r=>(agree T t z (active f k b t z r)).mpr r⟩


theorem prune (f : Screen F) (fit : Fits F G H) (u : ¬F X) (a : H X) (d : ¬X y)
    (h : G Y) (m : Y y) (k : part Y (insert X y)) : G (insert X y) := by
  have e : supSet X Y = insert X y := by
    funext j
    apply propext
    exact ⟨fun z=>z.elim Or.inl (fun r=>k r),fun z=>z.imp id (fun (r:j=y)=>r ▸ m)⟩
  exact fit.first (f.add u d) (e ▸ fit.closed.sup a (fit.bound h))

theorem disjointBulk {B : I → I → Prop}
    (ir : ∀ i, ¬B i i) (asym : ∀ i j,B i j → ¬B j i)
    (h : part X (B x)) (r : part (fun i=>¬X i) (B y)) : False := by
  have u : ¬X x := fun t=>ir x (h t)
  have v : X y := Classical.byContradiction fun t=>ir y (r t)
  exact asym x y (h v) (r u)
end Inquiry
end Spectrum.History.Commands
#print axioms Spectrum.History.Commands.Inquiry.compatible
#print axioms Spectrum.History.Commands.Inquiry.union2
#print axioms Spectrum.History.Commands.Inquiry.meet2
#print axioms Spectrum.History.Commands.Inquiry.active
#print axioms Spectrum.History.Commands.Inquiry.complete2
#print axioms Spectrum.History.Commands.Inquiry.prune
#print axioms Spectrum.History.Commands.Inquiry.disjointBulk
