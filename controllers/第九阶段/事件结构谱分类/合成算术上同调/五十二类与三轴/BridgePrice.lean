import Std
namespace Spectrum.History.Counter
namespace Tight

theorem secondLayer {i j a b o v : Nat} (hi : i ≤ a) (hj : j ≤ b) 
    (iso : 45+i+j ≤ o+a+b)
    (pick : v = max 2 (a-i) + max 2 (b-j)) :
    4 ≤ v ∧ 45 ≤ o+v := by omega

theorem sumBudget {v w o p : Nat} (va : 4 ≤ v) (wa : 4 ≤ w) (oa : 12 ≤ o) (pa : 12 ≤ p)
    (a : 45 ≤ o+v) (b : 45 ≤ p+w) : 328 ≤ v*p+w*o := by
  have h : (v-4)*8 ≤ (v-4)*p := Nat.mul_le_mul_left _ (by omega)
  have k : (w-4)*8 ≤ (w-4)*o := Nat.mul_le_mul_left _ (by omega)
  have e : v*p = (v-4)*p+4*p := by rw [← Nat.add_mul, Nat.sub_add_cancel va]
  have f : w*o = (w-4)*o+4*o := by rw [← Nat.add_mul, Nat.sub_add_cancel wa]
  omega

theorem freePair {p q n : Nat} (large : 54 ≤ q) (h : 52 ≤ p) (bill : p*q ≤ n) :
    2808 ≤ n := by
  exact Nat.le_trans (Nat.mul_le_mul h large) bill

theorem extraChart {m z n : Nat} (large : 54 ≤ m) (tags : 144 ≤ z+2*m)
    (bill : 51*m+3*z ≤ n) : 2862 ≤ n := by omega

/-- Meet a 52 projection, or pay the exact 53 by 53 floor or more. -/
def Floor (p q n : Nat) :=
  2704 ≤ n ∧ (53 ≤ p ∨ 53 ≤ q → 2756 ≤ n) ∧ (53 ≤ p → 53 ≤ q → 2807 ≤ n)

theorem twoPrices {p q r s l h : Nat}
    (x : 53 ≤ p ∨ 53 ≤ r) (y : 53 ≤ q ∨ 53 ≤ s)
    (u : Floor p q l) (v : Floor r s h) :
    5511 ≤ l+h ∧ 13726 ≤ 3*l+2*h := by
  unfold Floor at *
  omega

theorem largeSection {r i n : Nat} (price : 50*r+i ≤ n)
    (w : 53 ≤ r ∨ (r = 52 ∧ 41 ≤ i)) : 2641 ≤ n := by omega

theorem smallSection {p q n : Nat} (x : 52 ≤ p) (y : 52 ≤ q) (hi : 105 ≤ p+q)
    (bill : 43*51+3*50+3*p+2*q+6*2 ≤ n) : 2617 ≤ n := by omega

theorem onePattern {n L d f t : Nat} (price : 5511 ≤ f)
    (cases : (2617 ≤ L ∧ 436 ≤ d ∧ 144 ≤ t) ∨ (2641 ≤ L ∧ 348 ≤ d))
    (bill : 40*L+5*f+4*d+t ≤ n) : 134123 ≤ n := by omega

theorem twoPricesNoPattern {n L f extra : Nat}
    (cases : (2641 ≤ L ∧ 13726 ≤ f) ∨
      (328 ≤ extra ∧ ((2617 ≤ L ∧ 13726 ≤ f) ∨ (2595 ≤ L ∧ 5*2807 ≤ f))))
    (bill : 43*L+3*2500+f+3*extra ≤ n) : 134104 ≤ n := by omega

theorem tightExcluded {n : Nat} (cases : 134123 ≤ n ∨ 134104 ≤ n) :
    2578*52 < n := by omega

end Tight
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Tight.secondLayer
#print axioms Spectrum.History.Counter.Tight.sumBudget
#print axioms Spectrum.History.Counter.Tight.freePair
#print axioms Spectrum.History.Counter.Tight.extraChart
#print axioms Spectrum.History.Counter.Tight.twoPrices
#print axioms Spectrum.History.Counter.Tight.largeSection
#print axioms Spectrum.History.Counter.Tight.smallSection
#print axioms Spectrum.History.Counter.Tight.onePattern
#print axioms Spectrum.History.Counter.Tight.twoPricesNoPattern
#print axioms Spectrum.History.Counter.Tight.tightExcluded
