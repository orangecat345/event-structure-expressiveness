import Std
namespace Spectrum.History.Counter

namespace Sections

/-- Two stages of common deletion keep the same offset. -/
theorem slide {x y m z : Nat} (h : m ≤ x) (u : z ≤ m) :
    (y ≥ x-m ∧ y-(x-m) ≥ m-z) ↔ y ≥ x-z := by omega

theorem compose {x y m z : Nat} (h : m ≤ x) (u : z ≤ m) :
    y-(x-m)-(m-z) = y-(x-z) := by omega

theorem meet {A B : Type} (atRow : A → B → Prop)
    (ok : (B → Prop) → Prop)
    (closed : ∀ z P, (∀ v, P v → atRow z v) → ok P)
    {z : A} (P Q : B → Prop) (left : ∀ v, P v → atRow z v)
    (right : ∀ v, Q v → atRow z v) : ok (fun v => P v ∨ Q v) := by
  apply closed z
  intro v h
  exact h.elim (left v) (right v)

/-- Conditional score after summing all rows. Variables are integral counts;
    no division by the probability of the event is required. -/
theorem lift {k e aE aRest hE hRest neg : Int}
    (equality : k*e ≤ aE + hE - neg)
    (costOfComplement : 0 ≤ aRest) (lawOfComplement : 0 ≤ hRest)
    (dropped : 0 ≤ neg) :
    k*e - ((aE + aRest) + (hE + hRest)) ≤ 0 := by omega

theorem coefficient {I : Type} (forbidden : I → Prop)
    (c w : I → Int) (hc : ∀ i, c i < 0 → forbidden i)
    (hw : ∀ i, 0 ≤ w i) (vanish : ∀ i, forbidden i → w i = 0)
    (i : I) : 0 ≤ c i * w i := by
  by_cases h : c i < 0
  · simp [vanish i (hc i h)]
  · exact Int.mul_nonneg (by omega) (hw i)

theorem price {r palette paid shift slope : Int}
    (mass : 207639168*r + shift - slope ≤ paid)
    (moves : 0 ≤ shift) (laws : slope ≤ 0)
    (cap : paid ≤ 4719072*palette) : 44*r ≤ palette := by omega

theorem weaker {r palette paid shift fee : Int}
    (mass : 3864*r + shift - fee ≤ paid)
    (moves : 0 ≤ shift) (laws : fee ≤ 180*r)
    (cap : paid ≤ 84*palette) : 307*r ≤ 7*palette := by omega

theorem cyclic {r palette x : Nat}
    (base : 44*r ≤ x) (special : x + 7*r ≤ palette) :
    51*r ≤ palette := by omega

end Sections
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Sections.slide
#print axioms Spectrum.History.Counter.Sections.compose
#print axioms Spectrum.History.Counter.Sections.meet
#print axioms Spectrum.History.Counter.Sections.lift
#print axioms Spectrum.History.Counter.Sections.coefficient
#print axioms Spectrum.History.Counter.Sections.price
#print axioms Spectrum.History.Counter.Sections.weaker
#print axioms Spectrum.History.Counter.Sections.cyclic
