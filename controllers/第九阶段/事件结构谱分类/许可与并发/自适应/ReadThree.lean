import Std
namespace Spectrum.History.Commands
open scoped Classical
namespace Inquiry
set_option maxHeartbeats 750000

variable {I : Type} {p q s : I → I → Prop} {X Y Z B : I → Prop} {x y z : I}

/-- Column universe excludes the target. p x y means that x entails y. -/
structure Ordered (p : I → I → Prop) : Prop where
  ref : ∀ x,p x x
  trans : ∀ {x y z}, p x y → p y z → p x z

def ideal (p : I → I → Prop) (X : I → Prop) :=
  ∀ ⦃x y⦄, X x → p x y → X y
def without (x : I) (z : I) := z≠x
def insert (X : I → Prop) (x z : I) := X z ∨ z=x
def part (X Y : I → Prop) := ∀ ⦃x⦄, X x → Y x
def receiving (p : I → I → Prop) (x : I) := ¬ideal p (without x)

theorem received (e : p x y) (t : x≠y) : receiving p y :=
  fun a => a t e rfl

theorem localized (h : Ordered p) (u : receiving p x) :
    ideal p (p x) ∧ part (p x) (receiving p) := by
  refine ⟨fun _ _ a b=>h.trans a b,?_⟩
  intro y e
  by_cases t : x=y
  · rwa [←t]
  exact received e t

def largest (p : I → I → Prop) (B : I → Prop) (y z : I) :=
  ∃ X, part X B ∧ ideal p X ∧ ¬X y ∧ X z

theorem largestRule (h : Ordered p) :
    largest p (receiving p) y x ↔ receiving p x ∧ ¬p x y := by
  constructor
  · rintro ⟨X,b,t,m,u⟩
    exact ⟨b u,fun v=>m (t u v)⟩
  · rintro ⟨a,b⟩
    exact ⟨p x,(localized h a).2,(localized h a).1,b,h.ref _⟩

theorem principal (h : Ordered p) (u : receiving p x) :
    p x y ↔ ¬largest p (receiving p) y x := by rw [largestRule h];simp [u]

theorem edge (h : Ordered p) (u : ¬receiving p x) (v : receiving p y) :
    ¬p x y ↔ ideal p (insert (largest p (receiving p) y) x) := by
  constructor
  · intro m a b r e
    rcases r with r|r
    · obtain ⟨X,k,t,i,j⟩:=r
      exact .inl ⟨X,k,t,i,t j e⟩
    subst a
    by_cases w : x=b
    · exact .inr w.symm
    exact .inl ((largestRule h).mpr ⟨received e w,fun t=>m (h.trans e t)⟩)
  · intro r e
    rcases r (.inr (rfl : x=x)) e with a|a
    · obtain ⟨X,_,_,t,k⟩:=a
      exact t k
    · exact u (a ▸ v)

/-- Three batches. First determine B by co-singletons, then all subsets of B.
    The third batch depends only on these answers. -/
theorem complete3 (a : Ordered p) (b : Ordered q)
    (first : ∀ i,ideal p (without i) ↔ ideal q (without i))
    (second : ∀ X,part X (receiving p) → (ideal p X ↔ ideal q X))
    (third : ∀ x y, ¬receiving p x → receiving p y →
      (ideal p (insert (largest p (receiving p) y) x) ↔
       ideal q (insert (largest p (receiving p) y) x))) : p=q := by
  have r : receiving p=receiving q :=
    funext fun x=>propext (not_congr (first x))
  have w : ∀ y, largest p (receiving p) y = largest q (receiving q) y := by
    intro y
    rw [←r]
    funext t
    apply propext
    exact ⟨fun ⟨X,k,h,i,j⟩=>⟨X,k,(second _ k).mp h,i,j⟩,
      fun ⟨X,k,h,i,j⟩=>⟨X,k,(second _ k).mpr h,i,j⟩⟩
  funext i j
  apply propext
  by_cases e : i=j
  · subst j;exact iff_of_true (a.ref _) (b.ref _)
  by_cases v : receiving p j
  · by_cases u : receiving p i
    · rw [principal a u,principal b (show receiving q i by rwa [←r]),w]
    have s:=third i j u v
    rw [←edge a u v,w,←edge b (show ¬receiving q i by rwa [←r])
      (show receiving q j by rwa [←r])] at s
    exact Classical.not_not.symm.trans (Iff.trans (not_congr s) Classical.not_not)
  · have y : ¬receiving q j := by rwa [←r]
    exact iff_of_false (fun t=>v (received t e)) (fun t=>y (received t e))

end Inquiry
end Spectrum.History.Commands
#print axioms Spectrum.History.Commands.Inquiry.received
#print axioms Spectrum.History.Commands.Inquiry.localized
#print axioms Spectrum.History.Commands.Inquiry.largestRule
#print axioms Spectrum.History.Commands.Inquiry.principal
#print axioms Spectrum.History.Commands.Inquiry.edge
#print axioms Spectrum.History.Commands.Inquiry.complete3
