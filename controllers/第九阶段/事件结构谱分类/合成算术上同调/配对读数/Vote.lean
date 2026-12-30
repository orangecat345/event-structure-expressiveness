import QueryBounds
namespace Spectrum.History.Counter

namespace Noisy

/-- Signed coordinates have been oriented so that the currently
    nonzero correlations being used in each lemma are positive. -/
def mag (x : Int) := if x < 0 then -x else x
def pot (a b c d : Int) := mag a + mag b + max (mag c) (mag d)

theorem slack {a b c d n x y u v : Int} (h : pot a b c d ≤ n)
    (p : -1 ≤ x ∧ x ≤ 1) (q : -1 ≤ y ∧ y ≤ 1) (r : -1 ≤ u ∧ u ≤ 1)
    (s : -1 ≤ v ∧ v ≤ 1) :
    pot (a+x) (b+y) (c+u) (d+v) ≤ n+3 := by
  have g : ∀ i j, -1 ≤ j ∧ j ≤ 1 → mag (i+j) ≤ mag i+1 := by
    intro i j ij
    unfold mag
    split <;> split <;> omega
  have px := g a x p
  have py := g b y q
  have pu := g c u r
  have pv := g d v s
  unfold pot at *
  omega

theorem two_live {a b c d n x u v : Int} (h : pot a b c d ≤ n+2)
    (p : 0 < a) (q : 0 < b)
    (t : -1 ≤ x ∧ x ≤ 1) (r : -1 ≤ u ∧ u ≤ 1) (s : -1 ≤ v ∧ v ≤ 1) :
    pot (a+x) (b-x) (c+u) (d+v) ≤ n+3 := by
  have j : mag (a+x)+mag (b-x) = mag a+mag b := by
    unfold mag
    split <;> split <;> split <;> split <;> omega
  have g : ∀ i j, -1 ≤ j ∧ j ≤ 1 → mag (i+j) ≤ mag i+1 := by
    intro i j ij
    unfold mag
    split <;> split <;> omega
  have pu := g c u r
  have pv := g d v s
  unfold pot at *
  omega

theorem one_live {a c d n x y : Int} (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (u : a+c ≤ n+2) (v : a+d ≤ n+2)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    pot (a+x) y (c-x) (d-x) ≤ n+3 := by
  unfold pot mag
  split <;> split <;> split <;> split <;> omega

theorem one_rival {a c n x y z : Int} (ha : 0 < a) (hc : 2 ≤ c)
    (u : a+c ≤ n+2) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (hz : -1 ≤ z ∧ z ≤ 1) :
    pot (a+x) y (c-x) z ≤ n+3 := by
  unfold pot mag
  split <;> split <;> split <;> split <;> omega

theorem not_full {a b n m e : Nat} (f : n ≤ 2*e) (u : Repeat m e)
    (s : a+b ≤ n) : a < m ∨ b < m := by
  unfold Repeat at u
  omega

theorem available {n m e a c i : Int} (f : n ≤ 2*e) (u : e < m)
    (r : n < a+c) (apart : a+c ≤ 2*(n-i)) : i < m := by omega

theorem terminal {e a b c d : Nat}
    (s : (2*a+1)+(2*b+1)+max (2*c+1) (2*d+1) ≤ (2*e+1)+2) :
    (a+1)+(b+1)+max (c+1) (d+1) ≤ e+3 := by omega

theorem separate {e m a b i j : Nat} (u : Repeat m e) (p : i ≤ m) (q : j ≤ m)
    (v : a+b+i+j ≤ 2*e+2) :
    a+b ≤ (m-i)+(m-j)+1 := by
  unfold Repeat at u
  omega

/-- At a saturated column there is at least one further prequeried
    differing position for one of the two middle candidates. -/
theorem spare {e m a b j : Nat} (s : 0 < j)
    (v : a+b+m+j ≤ 2*e+2) (c : 0 < a) : b ≤ 2*e-m := by omega

theorem finish {e m a b s t : Nat}
    (prev : s+a+b ≤ e+3) (linear : t+1 ≤ a+b+(2*e-m)) :
    2*e+1+s+t ≤ equalSize e m := by
  unfold equalSize
  omega

end Noisy
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Noisy.slack
#print axioms Spectrum.History.Counter.Noisy.two_live
#print axioms Spectrum.History.Counter.Noisy.one_live
#print axioms Spectrum.History.Counter.Noisy.one_rival
#print axioms Spectrum.History.Counter.Noisy.not_full
#print axioms Spectrum.History.Counter.Noisy.available
#print axioms Spectrum.History.Counter.Noisy.terminal
#print axioms Spectrum.History.Counter.Noisy.separate
#print axioms Spectrum.History.Counter.Noisy.spare
#print axioms Spectrum.History.Counter.Noisy.finish
