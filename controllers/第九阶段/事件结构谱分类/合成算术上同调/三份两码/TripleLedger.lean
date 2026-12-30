import Std
namespace Spectrum.History.Counter
namespace Third

theorem twoStandards {n : Nat} (h : 40*50+10*53+10*8 ≤ n) : 2610 ≤ n := by omega

theorem mixedStandard {n p q : Nat} (h : 40*51+5*(p+q)+4*8 ≤ n)
    (u : 52 ≤ p) (v : 52 ≤ q) (w : 53 ≤ p ∨ 53 ≤ q) : 2597 ≤ n := by omega

theorem noForkSide {n p : Nat} (k : 52 ≤ p)
    (l : p = 52 → 5*2756+24*52 ≤ n)
    (h : 53 ≤ p → 5*2779+24*51 ≤ n) : 15028 ≤ n ∧ (n = 15028 → p = 52) := by
  by_cases a : p = 52
  · have := l a
    omega
  · have := h (by omega)
    omega

theorem noForkStandard {n a b p q : Nat} (h : 40*2600+a+b ≤ n)
    (l : 15028 ≤ a ∧ (a = 15028 → p = 52)) (r : 15028 ≤ b ∧ (b = 15028 → q = 52)) :
    134056 ≤ n ∧ (n = 134056 → p = 52 ∧ q = 52) := by
  constructor
  · omega
  intro e
  exact ⟨l.2 (by omega),r.2 (by omega)⟩

theorem noForkExpanded {n : Nat} (h : 40*2600+9*2756+12*2*50+41*51+8*260 ≤ n) :
    134175 ≤ n := by omega

theorem noForkRestricted {n : Nat}
    (h : 40*2643+10*2756+8*104 ≤ n ∨ 40*2643+5*(2704+2756)+4*(154+106) ≤ n ∨
         40*2652+5*(2704+2756)+8*104 ≤ n) : 134060 ≤ n := by omega

theorem retainedPair {n : Nat}
    (h : 40*2595+10*2704+8*460 ≤ n ∨ 40*2595+5*(2756+2779)+8*340 ≤ n ∨
         40*2600+5*(2756+2779)+8*300 ≤ n ∨ 40*2599+5*(2704+2756)+8*340+144 ≤ n ∨
         40*2620+5*(2704+2756)+8*300 ≤ n) : 134075 ≤ n := by omega

theorem retainedOne {n : Nat}
    (h : 40*2648+5*(2704+2807)+8*101 ≤ n ∨ 40*2619+5*(2704+2807)+8*204+144 ≤ n ∨
         40*2619+5*(2704+2807)+8*204+192 ≤ n) : 134091 ≤ n := by omega

theorem roughSize {u n l : Nat} (k : 14 ≤ u) (p : 2605+3*u ≤ l)
    (q : 45*min 2686 l+6*2500 ≤ n) : 134070 ≤ n := by omega

theorem twoOfThree {a b c x y z : Bool}
    (u : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c))
    (v : (x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)) : (a ∧ x) ∨ (b ∧ y) ∨ (c ∧ z) := by grind

/-- Three tags cover all points of a chart. A compatible chart point therefore
    belongs to a face meeting all three packings. -/
theorem fullTag {X : Type} (F : X → Prop) (hit : Fin 3 → X → Prop)
    (incompatible : X → X → Prop)
    (sep : ∀ i u v, hit i u → hit i v → u = v ∨ incompatible u v)
    (full : ∀ i, ∃ x, F x ∧ hit i x)
    (x : X) (chart : ∃ i, hit i x) (ok : ∀ v, F v → ¬ incompatible x v) : F x := by
  obtain ⟨i,q⟩ := chart
  obtain ⟨y,r,h⟩ := full i
  rcases sep i x y q h with k|k
  · exact k.symm ▸ r
  · exact False.elim (ok y r k)

/-- Pairwise subtraction counts exactly the cells with at least two misses. -/
theorem losses (a b c : Nat) (u : a ≤ 1) (v : b ≤ 1) (w : c ≤ 1) :
    (if 2 ≤ a+b+c then 1 else 0) + 2*a*b*c = a*b+a*c+b*c := by
  have i : a = 0 ∨ a = 1 := by omega
  have j : b = 0 ∨ b = 1 := by omega
  have k : c = 0 ∨ c = 1 := by omega
  rcases i with rfl|rfl <;> rcases j with rfl|rfl <;> rcases k with rfl|rfl <;> decide

/-- Inserting a protected third factor changes which corner coalescences the
    width budget permits, without changing the action alphabet of the pair. -/
theorem cannotImprove {n : Nat} (h :
    134056 ≤ n ∨ 134075 ≤ n ∨ 134091 ≤ n ∨ 134070 ≤ n ∨
    134206 ≤ n ∨ 134297 ≤ n ∨ 134266 ≤ n ∨ 134171 ≤ n) : 134056 ≤ n := by omega

end Third
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Third.twoStandards
#print axioms Spectrum.History.Counter.Third.mixedStandard
#print axioms Spectrum.History.Counter.Third.noForkSide
#print axioms Spectrum.History.Counter.Third.noForkStandard
#print axioms Spectrum.History.Counter.Third.noForkExpanded
#print axioms Spectrum.History.Counter.Third.noForkRestricted
#print axioms Spectrum.History.Counter.Third.retainedPair
#print axioms Spectrum.History.Counter.Third.retainedOne
#print axioms Spectrum.History.Counter.Third.roughSize
#print axioms Spectrum.History.Counter.Third.twoOfThree
#print axioms Spectrum.History.Counter.Third.fullTag
#print axioms Spectrum.History.Counter.Third.losses
#print axioms Spectrum.History.Counter.Third.cannotImprove
