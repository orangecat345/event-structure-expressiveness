import Std
namespace Spectrum.History.Counter
namespace LastAxis

variable {A B : Type}

/-- Any repeated pair needs two points of the unique extra maximal support.
    Each tag family can contribute at most two to that support. -/
theorem sevenSurvive (f : A → B) (extra : A → Prop)
    (pair : ∀ x y, x ≠ y → f x = f y → extra x ∧ extra y)
    (x : A) (small : ∀ y z, extra y → extra z →
      x ≠ y → x ≠ z → y = z) :
    ∀ y z, y ≠ x → z ≠ x → f y = f z → y = z := by
  intro y z a b e
  by_cases t : y = z
  · exact t
  · have g := pair y z t e
    exact small y z g.1 g.2 (Ne.symm a) (Ne.symm b)

theorem oneSideIntact {a b : Nat} (size : a+b ≤ 3) : a ≤ 1 ∨ b ≤ 1 := by omega

theorem visibleOnSmallSide (f : A → B) (extra : A → Prop)
    (pair : ∀ x y, x ≠ y → f x = f y → extra x ∧ extra y)
    (single : ∀ x y, extra x → extra y → x = y) :
    ∀ x y, f x = f y → x = y := by
  intro x y h
  by_cases t : x = y
  · exact t
  · have k := pair x y t h
    exact single x y k.1 k.2

theorem isolates {n u r : Nat} (range : 51 ≤ r ∧ r ≤ 53)
    (loss : u + 51 = r) (bill : 45 ≤ n + u*(r-48)) :
    35 ≤ n ∧ (r ≤ 52 → 41 ≤ n) ∧ (r = 51 → 45 ≤ n) := by
  have : r=51 ∨ r=52 ∨ r=53 := by omega
  rcases this with h|h|h <;> rw [h] at bill <;> simp at bill <;> omega

theorem extraTerm {l r o p d : Nat} (left : d ≤ l) (right : d ≤ r) :
    d*p+d*o ≤ l*p+r*o := Nat.add_le_add (Nat.mul_le_mul_right _ left) (Nat.mul_le_mul_right _ right)

theorem weightedStep {v p q d : Nat} (a : q ≤ v) (b : 7*q+d ≤ 7*p) :
    (7*q+d)*(p+(v-q)) ≤ 7*(v*p)+d*p := by
  have h := Nat.mul_le_mul_right (v-q) b
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_assoc] at h
  rw [Nat.mul_comm p (v-q)] at h
  have e : v*p = q*p+(v-q)*p := by
    rw [← Nat.add_mul, Nat.add_sub_of_le a]
  omega

theorem twoDirections {v w o p q d t : Nat} (a : q ≤ v) (b : q ≤ w)
    (z : 7*q+d ≤ 84) (x : 12 ≤ o) (y : 12 ≤ p)
    (s : t ≤ v+o) (h : t ≤ w+p) :
    (7*q+d)*(2*t-2*q) ≤ 7*(v*p+w*o)+d*p+d*o := by
  have u := weightedStep (d:=d) (p:=p) a (by omega)
  have j := weightedStep (d:=d) (p:=o) b (by omega)
  have m : 2*t-2*q ≤ p+(v-q)+(o+(w-q)) := by omega
  have k := Nat.mul_le_mul_left (7*q+d) m
  rw [Nat.mul_add] at k
  omega

theorem smallExtra {v w o p : Nat} (a : 4 ≤ v) (b : 4 ≤ w)
    (x : 12 ≤ o) (y : 12 ≤ p) (s : 45 ≤ v+o) (h : 45 ≤ w+p) :
    2460 ≤ 7*(v*p+w*o)+2*p+2*o :=
  twoDirections (d:=2) a b (by decide) x y s h

theorem mediumExtra {v w o p : Nat} (a : 2 ≤ v) (b : 2 ≤ w)
    (x : 12 ≤ o) (y : 12 ≤ p) (s : 41 ≤ v+o) (h : 41 ≤ w+p) :
    1170 ≤ 7*(v*p+w*o)+1*p+1*o :=
  twoDirections (d:=1) a b (by decide) x y s h

theorem largeExtra {v w o p : Nat} (a : 2 ≤ v) (b : 2 ≤ w)
    (x : 12 ≤ o) (y : 12 ≤ p) (s : 35 ≤ v+o) (h : 35 ≤ w+p) :
    990 ≤ 7*(v*p+w*o)+1*p+1*o :=
  twoDirections (d:=1) a b (by decide) x y s h

theorem lastPrice {n l f e : Nat} (cases :
    (2595 ≤ l ∧ 5614 ≤ f ∧ 2460 ≤ e) ∨ (2617 ≤ l ∧ 5511 ≤ f ∧ 2460 ≤ e) ∨
    (2641 ≤ l ∧ 5511 ≤ f ∧ 1170 ≤ e) ∨ (2650 ≤ l ∧ 5511 ≤ f ∧ 990 ≤ e))
    (spent : 40*l+5*f+e ≤ n) : 134330 ≤ n := by omega

end LastAxis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LastAxis.sevenSurvive
#print axioms Spectrum.History.Counter.LastAxis.oneSideIntact
#print axioms Spectrum.History.Counter.LastAxis.visibleOnSmallSide
#print axioms Spectrum.History.Counter.LastAxis.isolates
#print axioms Spectrum.History.Counter.LastAxis.extraTerm
#print axioms Spectrum.History.Counter.LastAxis.weightedStep
#print axioms Spectrum.History.Counter.LastAxis.twoDirections
#print axioms Spectrum.History.Counter.LastAxis.smallExtra
#print axioms Spectrum.History.Counter.LastAxis.mediumExtra
#print axioms Spectrum.History.Counter.LastAxis.largeExtra
#print axioms Spectrum.History.Counter.LastAxis.lastPrice
