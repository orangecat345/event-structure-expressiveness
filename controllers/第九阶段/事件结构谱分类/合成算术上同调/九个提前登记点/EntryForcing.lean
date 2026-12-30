import Std
namespace Spectrum.History.Counter
namespace Early

variable {X I C A : Type}

/-- A code in excess of one designated label for every maximal support. -/
def Spare (main : I → C) (c : C) : Prop := ∀ i, c ≠ main i

def Thin (R : X → C → Prop) :=
  ∀ x a b c, R x a → R x b → R x c → a = b ∨ a = c ∨ b = c

theorem privatePoint {H : I → X → Prop} {R : X → C → Prop} {main : I → C}
    (w : Thin R) (block : ∀ i x, H i x → R x (main i))
    (inj : Function.Injective main) {x : X} {c : C} (e : Spare main c)
    (r : R x c) {i j : I} (hi : H i x) (hj : H j x) : i = j := by
  rcases w x c (main i) (main j) r (block i x hi) (block j x hj) with h|h|h
  · exact False.elim (e i h)
  · exact False.elim (e j h)
  · exact inj h

theorem commonOwner {H : I → X → Prop} {R : X → C → Prop} {main : I → C}
    (w : Thin R) (block : ∀ i x, H i x → R x (main i)) (inj : Function.Injective main)
    (inside : ∀ c, ∃ i, ∀ x, R x c → H i x)
    {x y : X} {c : C} (e : Spare main c) (r : R x c) (s : R y c)
    {i j : I} (hi : H i x) (hj : H j y) : i = j := by
  obtain ⟨v,h⟩ := inside c
  exact (privatePoint w block inj e r hi (h x r)).trans
    (privatePoint w block inj e s (h y s) hj)

/-- An absent direct incidence must be entered from outside the primary rows. -/
theorem extraSource {R : X → C → Prop} {main : I → C} (step : A → X → X → Prop)
    (update : A → C → C) {y : X} {j : I}
    (incoming : ∃ a x c, R x c ∧ step a x y ∧ update a c = main j)
    (unserved : ∀ i a x, R x (main i) → step a x y → update a (main i) ≠ main j) :
    ∃ a x c, Spare main c ∧ R x c ∧ step a x y ∧ update a c = main j := by
  obtain ⟨a,x,c,r,h,d⟩ := incoming
  refine ⟨a,x,c,?_,r,h,d⟩
  intro i e
  subst c
  exact unserved i a x r h d

theorem forcedImage {H : I → X → Prop} {R : X → C → Prop} {main : I → C}
    (step : A → X → X → Prop) (update : A → C → C)
    (exactRow : ∀ i x, R x (main i) → H i x)
    (forward : ∀ a x y c, R x c → step a x y → R y (update a c))
    {a : A} {i : I} {c : C} (target : update a c = main i) :
    ∀ x y, R x c → step a x y → H i y := by
  intro x y h k
  have r := forward a x y c h k
  rw [target] at r
  exact exactRow i y r

theorem doubleParent (f : C → C) (P : C → Prop) {u v : C} (ne : u ≠ v)
    (a : ∃ c, P c ∧ f c = u) (b : ∃ c, P c ∧ f c = v) :
    ∃ c d, P c ∧ P d ∧ c ≠ d := by
  obtain ⟨c,h,rfl⟩ := a
  obtain ⟨d,k,rfl⟩ := b
  exact ⟨c,d,h,k,fun p => ne (congrArg f p)⟩

theorem doubleGrandparent (f g : C → C) (P Q : C → Prop) {u v : C} (ne : u ≠ v)
    (a : ∃ c, P c ∧ f c = u) (b : ∃ c, P c ∧ f c = v)
    (prev : ∀ c, P c → ∃ e, Q e ∧ g e = c) :
    (∃ c d, P c ∧ P d ∧ c ≠ d) ∧ (∃ e h, Q e ∧ Q h ∧ e ≠ h) := by
  have k := doubleParent f P ne a b
  obtain ⟨c,d,h,w,n⟩ := k
  exact ⟨⟨c,d,h,w,n⟩,doubleParent g Q n (prev c h) (prev d w)⟩

end Early
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Early.privatePoint
#print axioms Spectrum.History.Counter.Early.commonOwner
#print axioms Spectrum.History.Counter.Early.extraSource
#print axioms Spectrum.History.Counter.Early.forcedImage
#print axioms Spectrum.History.Counter.Early.doubleParent
#print axioms Spectrum.History.Counter.Early.doubleGrandparent
