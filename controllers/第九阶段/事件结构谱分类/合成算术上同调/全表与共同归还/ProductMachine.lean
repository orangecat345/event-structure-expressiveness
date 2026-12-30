import Std
namespace Spectrum.History.Counter
namespace AllSeen
variable {X Y E A B Q : Type}

/-- A word in either factor can be run with the other factor fixed. -/
inductive Reach (r : X → X → Prop) : X → X → Prop where
  | nil (x : X) : Reach r x x
  | next {x z y : X} : Reach r x z → r z y → Reach r x y

def PairStep (r : X → X → Prop) (s : Y → Y → Prop) (u v : X × Y) :=
  (r u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ s u.2 v.2)

theorem projectWalk {r : X → X → Prop} {s : Y → Y → Prop} {u v : X × Y}
    (p : Reach (PairStep r s) u v) : Reach r u.1 v.1 ∧ Reach s u.2 v.2 := by
  induction p with
  | nil => exact ⟨.nil _,.nil _⟩
  | next _ step ih =>
    rcases step with ⟨h,k⟩|⟨h,k⟩
    · exact ⟨.next ih.1 h,k ▸ ih.2⟩
    · exact ⟨h ▸ ih.1,.next ih.2 k⟩

theorem pairWalk {r : X → X → Prop} {s : Y → Y → Prop} {x x' : X} {y y' : Y}
    (h : Reach r x x') (k : Reach s y y') :
    Reach (PairStep r s) (x,y) (x',y') := by
  induction k with
  | nil =>
    induction h with
    | nil => exact .nil _
    | next _ e ih => exact .next ih (.inl ⟨e,rfl⟩)
  | next _ e ih => exact .next ih (.inr ⟨rfl,e⟩)

theorem widthProduct {P : X → A → Prop} {F : Y → B → Prop}
    (two : ∀ x a b c, P x a → P x b → P x c → a=b ∨ a=c ∨ b=c)
    (pure : ∀ y u v, F y u → F y v → u=v)
    (x : X) (y : Y) (a b c : A × B)
    (p : P x a.1 ∧ F y a.2) (q : P x b.1 ∧ F y b.2) (r : P x c.1 ∧ F y c.2) :
    a=b ∨ a=c ∨ b=c := by
  rcases two x a.1 b.1 c.1 p.1 q.1 r.1 with h|h|h
  · exact .inl (Prod.ext h (pure y a.2 b.2 p.2 q.2))
  · exact .inr (.inl (Prod.ext h (pure y a.2 c.2 p.2 r.2)))
  · exact .inr (.inr (Prod.ext h (pure y b.2 c.2 q.2 r.2)))

def dense (x y : Nat) := x*52+y
theorem denseBound {x y : Nat} (a : x < 2578) (b : y < 52) : dense x y < 134056 := by
  unfold dense
  omega

theorem denseOne {x y a b : Nat} (v : y < 52) (w : b < 52)
    (h : dense x y = dense a b) : x=a ∧ y=b := by
  unfold dense at h
  omega

theorem denseAll {k : Nat} (h : k < 134056) :
    k/52 < 2578 ∧ k%52 < 52 ∧ dense (k/52) (k%52) = k := by
  unfold dense
  omega

end AllSeen
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.AllSeen.projectWalk
#print axioms Spectrum.History.Counter.AllSeen.pairWalk
#print axioms Spectrum.History.Counter.AllSeen.widthProduct
#print axioms Spectrum.History.Counter.AllSeen.denseBound
#print axioms Spectrum.History.Counter.AllSeen.denseOne
#print axioms Spectrum.History.Counter.AllSeen.denseAll
