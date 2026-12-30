import Std
namespace Spectrum.History.Counter
namespace Odd

variable {S A V C : Type}

/-- The step relation is partial; transitions need only agree where both are legal. -/
structure Stable (t : A → S → S → Prop) (r : S → S → Prop) : Prop where
  refl : ∀ x, r x x
  symm : ∀ {x y}, r x y → r y x
  trans : ∀ {x y z}, r x y → r y z → r x z
  step : ∀ {a x y u v}, r x y → t a x u → t a y v → r u v

def Identifies (H : V → S → Prop) (U : V → Prop) (r : S → S → Prop) : Prop :=
  ∀ i, U i → ∀ x y, H i x → H i y → r x y

def Inside (H : V → S → Prop) (r : S → S → Prop) : Prop :=
  ∀ x, ∃ i, ∀ y, r x y → H i y

def Can (t : A → S → S → Prop) (H : V → S → Prop) (U : V → Prop) : Prop :=
  ∃ r, Stable t r ∧ Inside H r ∧ Identifies H U r

def Forced (t : A → S → S → Prop) (H : V → S → Prop) (U : V → Prop) (x y : S) : Prop :=
  ∀ r, Stable t r → Identifies H U r → r x y

variable (t : A → S → S → Prop) (H : V → S → Prop) (U : V → Prop)

theorem forcedStable : Stable t (Forced t H U) where
  refl x _ h _ := h.refl x
  symm h _ H' k := H'.symm (h _ H' k)
  trans h g _ H' k := H'.trans (h _ H' k) (g _ H' k)
  step h a b _ H' k := H'.step (h _ H' k) a b

theorem forcedIdentifies : Identifies H U (Forced t H U) :=
  fun i u x y a b _ _ k => k i u x y a b

theorem leastTest : Can t H U ↔ Inside H (Forced t H U) := by
  constructor
  · rintro ⟨r, s, h, q⟩ x
    obtain ⟨i,k⟩ := h x
    exact ⟨i,fun y e => k y (e r s q)⟩
  · intro h
    exact ⟨_,forcedStable t H U,h,forcedIdentifies t H U⟩

theorem hereditary {W : V → Prop} (sub : ∀ i, W i → U i) (h : Can t H U) :
    Can t H W := by
  obtain ⟨r,h1,h2,h3⟩ := h
  exact ⟨r,h1,h2,fun i x => h3 i (sub i x)⟩

def Antichain (F : V → S → Prop) : Prop :=
  ∀ i j, (∀ x, F i x → F j x) → ∀ x, F j x → F i x

theorem exactBlock (a : Antichain H) {r : S → S → Prop}
    (k : Inside H r) (f : Identifies H U r) {i : V} (hi : U i) {x : S} (hx : H i x) :
    ∀ y, r x y ↔ H i y := by
  obtain ⟨j,h⟩ := k x
  have le : ∀ z, H i z → H j z := fun z hz => h z (f i hi x z hx hz)
  intro y
  exact ⟨fun b => a i j le y (h y b),f i hi x y hx⟩

/-- Cover every maximal support. No equality test on illegal transitions. -/
def Directions (t' : A → S → S → Prop) (F : V → S → Prop) (D : Type) : Prop :=
  ∃ R : D → S → S → Prop, (∀ c, Stable t' (R c) ∧ Inside F (R c)) ∧
    ∀ i, ∃ c, ∀ x y, F i x → F i y → R c x y

theorem coloringCriterion :
    Directions t H C ↔ ∃ color : V → C, ∀ c, Can t H (fun i => color i = c) := by
  constructor
  · rintro ⟨r,h,w⟩
    obtain ⟨color,hc⟩ := Classical.skolem.mp w
    refine ⟨color,fun c => ⟨r c,(h c).1,(h c).2,?_⟩⟩
    intro i hi
    rw [← hi]
    exact hc i
  · rintro ⟨color,h⟩
    obtain ⟨r,hr⟩ := Classical.skolem.mp h
    exact ⟨r,fun c => ⟨(hr c).1,(hr c).2.1⟩,fun i => ⟨color i,(hr (color i)).2.2 i rfl⟩⟩

theorem separated (bad : ¬ Can t H U) {r : S → S → Prop} (s : Stable t r)
    (k : Inside H r) : ¬ Identifies H U r :=
  fun f => bad ⟨r,s,k,f⟩

theorem singletonObstruction {i : V} (bad : ¬ Can t H (fun j => j = i)) :
    ¬ Directions t H C := by
  intro d
  obtain ⟨color,p⟩ := (coloringCriterion t H).mp d
  exact bad (hereditary t H _ (fun j hj => congrArg color hj) (p (color i)))

end Odd
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Odd.forcedStable
#print axioms Spectrum.History.Counter.Odd.forcedIdentifies
#print axioms Spectrum.History.Counter.Odd.leastTest
#print axioms Spectrum.History.Counter.Odd.hereditary
#print axioms Spectrum.History.Counter.Odd.exactBlock
#print axioms Spectrum.History.Counter.Odd.coloringCriterion
#print axioms Spectrum.History.Counter.Odd.separated
#print axioms Spectrum.History.Counter.Odd.singletonObstruction
