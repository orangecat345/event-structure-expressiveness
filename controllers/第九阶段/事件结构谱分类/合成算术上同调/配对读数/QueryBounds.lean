import Std
namespace Spectrum.History.Counter

namespace Noisy
def evenSize (e : Nat) := 4 * e + 3
def equalSize (e m : Nat) := 3 * e + 3 + (2*e-m)
def bitSize (e m : Nat) := max (3*e+3-e%2) (6*e+3-2*m)

def Repeat (m e : Nat) := e + 1 ≤ m

/-- On a fixed set of probes every two distinct columns can carry
    the full difference between opposite answers. -/
theorem fixed_lower {a b c d e : Nat}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (dist : 2*e < a+b) :
    evenSize e ≤ a+b+c+d := by
  unfold evenSize
  omega

theorem fixed_upper (e m : Nat) (ok : Repeat m e) :
    e + (e+1) + (e+1) + (e+1) = evenSize e ∧
      2*e < e+(e+1) ∧ e+1 ≤ m := by
  unfold Repeat at ok
  unfold evenSize
  omega

theorem honest_lower {a b c d e : Nat} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (dist : e < a+b) :
    3*e+3-e%2 ≤ a+b+c+d-1+(e+1) := by omega

/-- A binary answer can agree with at least two out of three candidates.
    Once one dies, keep both survivors until only one unit of weight remains. -/
theorem majority (a b c : Bool) :
    ∃ x : Bool, ((a == x).toNat+(b == x).toNat+(c == x).toNat) ≥ 2 := by
  revert a b c
  decide

theorem three_weights {e k h a b : Nat}
    (before : 3*(e+1) ≤ k+a+b) (after : a+b ≤ h+1) :
    3*e+3 ≤ 1+k+h := by omega

/-- An odd transcript with only two possible distinctions still needs
    at least the sum of remaining weights minus one more queries. -/
theorem odd_two {e a b c d t : Nat} (x : a ≤ e) (y : b ≤ e)
    (z : e < c) (w : e < d)
    (h : (e+1-a)+(e+1-b) ≤ t+1) :
    evenSize e ≤ a+b+c+d+t := by
  unfold evenSize
  omega

theorem bit_cap {e m i j k l : Nat} (hi : i ≤ m)
    (x : 2*e < i+j) (y : 2*e < i+k) (z : 2*e < i+l) :
    6*e+3-2*m ≤ i+j+k+l := by omega

theorem sum_cap {e m i j k l : Nat} (hi : i ≤ m) (y : e < j)
    (x : 2*e < i+k) (z : 2*e < i+l) (u : 3*e+3 ≤ i+j+k+l) :
    equalSize e m ≤ i+j+k+l := by
  unfold equalSize
  omega

theorem dominates (e m : Nat) (ok : Repeat m e) :
    bitSize e m ≤ equalSize e m ∧ equalSize e m ≤ evenSize e := by
  unfold Repeat at ok
  unfold bitSize equalSize evenSize
  omega

/-- Every pair of quota columns contains more than e agreeing positions.
    Therefore even a rival differing on just those two bits is excluded. -/
theorem rival {e a b other : Nat} (h : e < a+b) : e < a+b+other := by omega

theorem quota (e : Nat) :
    e < (e+1)/2+(e/2+1) ∧ e < (e/2+1)+(e/2+1) ∧
    (e+1)/2 + 3*(e/2+1) + e = 3*e+3-e%2 := by omega

theorem saturated {m e v : Nat}
    (deficit : v < e/2+1) (lost : m ≤ v+e) :
    e/2+1 ≤ e+1-v ∧
    v+3*(e+1-v)+e ≤ bitSize e m := by
  unfold bitSize
  omega

theorem no_second {m e v w : Nat} (ok : Repeat m e)
    (stop : v+w < e+1) (cost : m+m ≤ v+w+e) : False := by
  unfold Repeat at ok
  omega

theorem real_size :
    evenSize 15 = 63 ∧ equalSize 15 16 = 62 ∧ bitSize 15 16 = 61 ∧
    evenSize 1 = 7 ∧ equalSize 1 16 = 6 ∧ bitSize 1 16 = 5 := by decide
end Noisy
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Noisy.fixed_lower
#print axioms Spectrum.History.Counter.Noisy.fixed_upper
#print axioms Spectrum.History.Counter.Noisy.honest_lower
#print axioms Spectrum.History.Counter.Noisy.majority
#print axioms Spectrum.History.Counter.Noisy.three_weights
#print axioms Spectrum.History.Counter.Noisy.odd_two
#print axioms Spectrum.History.Counter.Noisy.bit_cap
#print axioms Spectrum.History.Counter.Noisy.sum_cap
#print axioms Spectrum.History.Counter.Noisy.dominates
#print axioms Spectrum.History.Counter.Noisy.rival
#print axioms Spectrum.History.Counter.Noisy.quota
#print axioms Spectrum.History.Counter.Noisy.saturated
#print axioms Spectrum.History.Counter.Noisy.no_second
#print axioms Spectrum.History.Counter.Noisy.real_size
