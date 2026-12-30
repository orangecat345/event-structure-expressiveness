import Std
namespace Spectrum.History.Counter

namespace Wreath

def floorBound : Nat → Nat
  | 0 => 57
  | n+1 => (101 * floorBound n + 1) / 2

theorem recurrence (a : Nat → Nat) (one : 57 ≤ a 0)
    (step : ∀ i, 101 * a i ≤ 2 * a (i+1)) (n) : floorBound n ≤ a n := by
  induction n with
  | zero => exact one
  | succ n ih =>
    have h := step n
    rw [floorBound]
    omega

theorem four : ∀ i : Fin 4, 52^(i.val+1) < floorBound i.val := by decide +kernel

theorem ends : floorBound 4 = 370780848 ∧ floorBound 4 ≤ 52^5 := by decide +kernel

theorem price_crossing (a b : Nat) (lo : 101 * 52^3 ≤ 2*a)
    (hi : a ≤ 52^4) (bad : floorBound 3 ≤ b) (ub : b ≤ 57*52^3) :
    2^30 < 293*a ∧ 293*a ≤ 2^31 ∧ 2^31 < 293*b ∧ 293*b ≤ 2^32 := by
  have e : floorBound 3 = 7342195 := by decide +kernel
  omega

theorem smallest (m : Nat) (s : m < 293)
    (g : 2^31 < 7342195 * m) : False := by omega

/-- Two reflections about the same fixed point have the same offset. -/
theorem multiply_negatives (b t : Int) (x : Int)
    (fix : b - x - x = 0) (more : t - x - x = 0) : t-b = 0 := by omega

end Wreath
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Wreath.recurrence
#print axioms Spectrum.History.Counter.Wreath.four
#print axioms Spectrum.History.Counter.Wreath.ends
#print axioms Spectrum.History.Counter.Wreath.price_crossing
#print axioms Spectrum.History.Counter.Wreath.smallest
#print axioms Spectrum.History.Counter.Wreath.multiply_negatives
