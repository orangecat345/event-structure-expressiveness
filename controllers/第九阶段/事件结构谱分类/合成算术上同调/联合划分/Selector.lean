import Std
namespace Spectrum.History.Counter

namespace Selector

variable {I Q : Type} {X : I → Type} {f : ((i : I) → X i) → Q}
variable {inactive easy : (i : I) → X i → Prop}

/-- Choose one coordinate by the common inactive mask. All other
coordinates use independent representatives. -/
def Take (off ok : (i : I) → X i → Prop) (pick : (I → Prop) → I)
    (x : (i : I) → X i) : Prop :=
  ∀ i, i ≠ pick (fun j => off j (x j)) → ok i (x i)

theorem inject (fixed : ∀ x y, f x = f y → ∀ i, inactive i (x i) ↔ inactive i (y i))
    (apart : ∀ x y, f x = f y → ∀ i, easy i (x i) → easy i (y i) → x i = y i)
    (axis : ∀ x y, f x = f y → ∀ j, (∀ i, i ≠ j → x i = y i) → x j = y j)
    (pick : (I → Prop) → I) {x y} (a : Take inactive easy pick x)
    (b : Take inactive easy pick y) (h : f x = f y) : x = y := by
  have eq : (fun j => inactive j (x j)) = (fun j => inactive j (y j)) :=
    funext fun i => propext (fixed x y h i)
  unfold Take at a b
  rw [← eq] at b
  let k := pick (fun j => inactive j (x j))
  have s : ∀ i, i ≠ k → x i = y i :=
    fun i e => apart x y h i (a i e) (b i e)
  funext i
  by_cases e : i = k
  · subst i
    exact axis x y h k s
  · exact s i e

/-- Disjoint nonempty sets on three tags cannot both have size at least two. -/
theorem two_of_three (a b : Fin 3 → Bool)
    (h : ∀ i, a i = true → b i = false)
    (m : (a 0).toNat + (a 1).toNat + (a 2).toNat ≥ 2)
    (n : (b 0).toNat + (b 1).toNat + (b 2).toNat ≥ 2) : False := by
  have t : ∀ i, (a i).toNat + (b i).toNat ≤ 1 := by
    intro i
    have g := h i
    cases e : a i <;> cases f : b i <;> simp_all
  have v := t 0
  have w := t 1
  have z := t 2
  omega

/-- Given the anchor incidence count, either use a whole anchor or all
classes with at least two tags. -/
theorem counts {z a b c r : Nat}
    (total : z + a + b = c + r) (inc : 3*z + 2*a + b = 3*c) :
    ∃ h, h ≤ r ∧ z + 2*r ≥ c + h ∧
      c + r - h ≤ max c (z+a) ∧ c + r - h ≥ z := by
  refine ⟨min b r, ?_⟩
  omega
end Selector
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Selector.inject
#print axioms Spectrum.History.Counter.Selector.two_of_three
#print axioms Spectrum.History.Counter.Selector.counts
