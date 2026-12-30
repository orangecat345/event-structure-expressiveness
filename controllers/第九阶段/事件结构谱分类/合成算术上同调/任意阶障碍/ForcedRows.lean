import Std
namespace Spectrum.History.Counter
namespace Universal

variable {X I C A : Type}

def AllIn (R : X → C → Prop) (h : I → C) (P : I → X → Prop) :=
  ∀ i x c, P i x → R x c → c = h i

/-- Reachability is relational at a cut. An exclusive witness fixes its
    label once all possible codes are accounted for. -/
theorem anchorInjection {R : X → C → Prop} {w : I → X} {h : I → C}
    (atAnchor : ∀ i, R (w i) (h i))
    (diff : ∀ i j c, i ≠ j → R (w i) c → ¬ R (w j) c) : Function.Injective h := by
  intro i j p
  apply Classical.byContradiction
  intro n
  exact diff i j (h j) n (p ▸ atAnchor i) (atAnchor j)

theorem privateUnique {R : X → C → Prop} {h : I → C} {w : I → X}
    (atAnchor : ∀ i, R (w i) (h i))
    (onto : Function.Surjective h) {P : I → X → Prop}
    (separate : ∀ i x, P i x → ∀ j c, i ≠ j → R x c → ¬ R (w j) c) :
    AllIn R h P := by
  intro i x c p r
  obtain ⟨j,rfl⟩ := onto c
  by_cases q : i = j
  · rw [q]
  · exact False.elim (separate i x p j _ q r (atAnchor j))

theorem forcedAlias {R : X → C → Prop} {h : I → C} {P : I → X → Prop}
    {step : A → X → X → Prop} {f : A → C → C}
    (total : ∀ x, ∃ c, R x c) (unique : AllIn R h P)
    (post : ∀ a x y c, R x c → step a x y → R y (f a c))
    {a : A} {x y u v : X} {i j : I} (p : P i x) (q : P i y)
    (s : step a x u) (t : step a y v) (r : P j v) : R u (h j) := by
  obtain ⟨c,x₀⟩ := total x
  obtain ⟨d,y₀⟩ := total y
  rw [unique i x c p x₀] at x₀
  rw [unique i y d q y₀] at y₀
  have e := unique j v _ r (post a y v _ y₀ t)
  rw [←e]
  exact post a x u _ x₀ s

theorem onlyOwners {R : X → C → Prop} {h : I → C} {w : I → X}
    (onto : Function.Surjective h) (atAnchor : ∀ i, R (w i) (h i))
    {H : I → X → Prop} (outside : ∀ i x, ¬ H i x → ∀ c, R x c → ¬ R (w i) c)
    {c : C} {x : X} (r : R x c) : ∃ i, c = h i ∧ H i x := by
  obtain ⟨i,rfl⟩ := onto c
  exact ⟨i,rfl,Classical.byContradiction fun z => outside i x z _ r (atAnchor i)⟩

/-- If a common target is unique at the support level then identical rows
    follow at the code level. This says nothing about the physical endpoint. -/
theorem sameTable {H : I → X → Prop} {f g : A → I → I}
    {a : A} {i : I} {F G : A → X → X → Prop}
    (same : ∀ x y, H i x → F a x y → ∃ v, G a x v ∧ ∀ j, H j y ↔ H j v)
    (verified : ∀ x y, H i x → G a x y → H (g a i) y)
    (unique : ∀ j, (∀ x y, H i x → F a x y → H j y) → j = f a i) :
    g a i = f a i := by
  apply unique
  intro x y p e
  obtain ⟨v,s,q⟩ := same x y p e
  exact (q _).mpr (verified _ _ p s)

theorem growth {R : X → C → Prop} {h : I → C} (inj : Function.Injective h)
    {x : X} {i j : I} (ne : i ≠ j) (p : R x (h i)) (q : R x (h j)) :
    ∃ a b, R x a ∧ R x b ∧ a ≠ b := ⟨_,_,p,q,fun k => ne (inj k)⟩

end Universal
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Universal.anchorInjection
#print axioms Spectrum.History.Counter.Universal.privateUnique
#print axioms Spectrum.History.Counter.Universal.forcedAlias
#print axioms Spectrum.History.Counter.Universal.onlyOwners
#print axioms Spectrum.History.Counter.Universal.sameTable
#print axioms Spectrum.History.Counter.Universal.growth
