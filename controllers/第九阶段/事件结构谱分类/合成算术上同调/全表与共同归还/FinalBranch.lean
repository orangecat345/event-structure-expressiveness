import Std
namespace Spectrum.History.Counter
namespace AllSeen

/-- t counts the physically isolated exclusive maxima on the more
    expensive of the two remaining axes. -/
theorem isolatedCharge {e t n : Nat} (k : e ≤ 3)
    (bill : 51*(51-e-t)+52*t+50*e ≤ n) : 2598+t ≤ n := by omega

theorem sectionCharge {t n : Nat} (l : t ≤ 39)
    (bill : 2686 ≤ n ∨ 2598+t ≤ n) : 2598+t ≤ n := by omega

theorem unpricedSide {t v o : Nat} (h : v ≤ t) (g : 48 ≤ v+o) :
    48-t ≤ o := by omega

theorem commonTags {t y z a b : Nat} (p : 48-t ≤ y) (q : 48-t ≤ z)
    (u : 2 ≤ a) (v : 2 ≤ b) : 4*(48-t) ≤ a*y+b*z := by
  have h := Nat.mul_le_mul u p
  have k := Nat.mul_le_mul v q
  omega

theorem bothTags {t y z a b : Nat} (p : 48-t ≤ y) (q : 48-t ≤ z)
    (u : 5 ≤ a) (v : 5 ≤ b) : 10*(48-t) ≤ a*y+b*z := by
  have h := Nat.mul_le_mul u p
  have k := Nat.mul_le_mul v q
  omega

theorem manyRoutes {t n : Nat} (k : 5 ≤ t)
    (bill : 40*(2598+t)+3*2500+8*2704+6*4*(48-t) ≤ n) :
    134284 ≤ n := by omega

theorem fiveRoutes {t n : Nat} (k : 5 ≤ t)
    (bill : 43*(2598+t)+3*2500+5*2704+3*10*(48-t) ≤ n) :
    134239 ≤ n := by omega

theorem outsideChart {n : Nat}
    (bill : 41*2603+11*2500 ≤ n ∨ 35*2603+18*2500 ≤ n) : 134223 ≤ n := by omega

/-- Numeric discharge after the geometric reductions. The price in
    the branch with a fork-free coordinate is attained by the product. -/
inductive Branch : Nat → Prop where
  | pureAxis {n : Nat} (w : 52*2578 ≤ n) : Branch n
  | large {n : Nat} (w : 134085 ≤ n) : Branch n
  | patterns {n : Nat} (w : 134075 ≤ n) : Branch n
  | onePattern {n : Nat} (w : 134330 ≤ n) : Branch n
  | outside {n : Nat} (w : 41*2603+11*2500 ≤ n) : Branch n
  | eight {n t : Nat} (a : 5 ≤ t)
      (b : 40*(2598+t)+3*2500+8*2704+6*4*(48-t) ≤ n) : Branch n
  | five {n t : Nat} (a : 5 ≤ t)
      (b : 43*(2598+t)+3*2500+5*2704+3*10*(48-t) ≤ n) : Branch n

theorem exactLower {n : Nat} (caseOf : Branch n) : 134056 ≤ n := by
  cases caseOf <;> omega

theorem productOptimum {attain : Nat → Prop}
    (classified : ∀ n, attain n → Branch n) (product : attain (2578*52)) :
    attain 134056 ∧ ∀ n, attain n → 134056 ≤ n :=
  ⟨product,fun n a => exactLower (classified n a)⟩

theorem bits {n : Nat} (w : n=134056) : 2^17 < n ∧ n ≤ 2^18 := by
  subst n
  decide

end AllSeen
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.AllSeen.isolatedCharge
#print axioms Spectrum.History.Counter.AllSeen.sectionCharge
#print axioms Spectrum.History.Counter.AllSeen.unpricedSide
#print axioms Spectrum.History.Counter.AllSeen.commonTags
#print axioms Spectrum.History.Counter.AllSeen.bothTags
#print axioms Spectrum.History.Counter.AllSeen.manyRoutes
#print axioms Spectrum.History.Counter.AllSeen.fiveRoutes
#print axioms Spectrum.History.Counter.AllSeen.outsideChart
#print axioms Spectrum.History.Counter.AllSeen.exactLower
#print axioms Spectrum.History.Counter.AllSeen.productOptimum
#print axioms Spectrum.History.Counter.AllSeen.bits
