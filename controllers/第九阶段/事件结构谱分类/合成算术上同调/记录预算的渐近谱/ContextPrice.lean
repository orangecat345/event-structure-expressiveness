import Std
namespace Spectrum.History.Counter

/-- The three coordinates correspond to budget plateaux 1, 2 and 4.
    Common scaling denominators have already been cleared. -/
def testX (x y z : Nat) :=
  5 * min (12*x) (3*y) + min (30*x) (min (15*y) (9*z))

def testY (x y z : Nat) :=
  5 * min (6*x) (3*y) + min (60*x) (min (15*y) (9*z))

theorem universalExchange (x y z : Nat) (hyz : y ≤ z) :
    testY x y z ≤ testX x y z ∧ 11 * testX x y z ≤ 15 * testY x y z := by
  unfold testX testY
  omega

/-- Unreduced measurement vector, with the last price repeated when
    the one-factor branch already fits at width two. -/
def rawX (x y z : Nat) :=
  5 * min (12*x) (min (3*y) (3*z)) + min (30*x) (min (15*y) (9*z))

def rawY (x y z : Nat) :=
  5 * min (6*x) (min (3*y) (3*z)) + min (60*x) (min (15*y) (9*z))

theorem suffix (x y z : Nat) :
    rawX x y z = testX x (min y z) z ∧ rawY x y z = testY x (min y z) z := by
  have a : min (3*y) (3*z) = 3*min y z := by omega
  have b : min (15*y) (9*z) = min (15*min y z) (9*z) := by omega
  unfold rawX rawY testX testY
  rw [a, b]
  exact ⟨rfl,rfl⟩

theorem allProfiles (x y z : Nat) :
    rawY x y z ≤ rawX x y z ∧ 11 * rawX x y z ≤ 15 * rawY x y z := by
  rw [(suffix x y z).1, (suffix x y z).2]
  exact universalExchange x _ _ (Nat.min_le_right y z)

theorem oneBit :
    testX 4 12 12 = 288 ∧ testY 4 12 12 = 228 ∧
    2^8 < testX 4 12 12 ∧ testX 4 12 12 ≤ 2^9 ∧
    2^7 < testY 4 12 12 ∧ testY 4 12 12 ≤ 2^8 := by decide

theorem maximumExchange :
    testX 4 16 16 = 360 ∧ testY 4 16 16 = 264 ∧
    11 * testX 4 16 16 = 15 * testY 4 16 16 := by decide

theorem reverseMaximum :
    0 < testX 1 1 1 ∧ testY 1 1 1 = testX 1 1 1 := by decide

theorem selfPrices :
    testX 1 40 40 = 90 ∧ testY 1 40 40 = 90 ∧
    testX 1 1 40 = 30 ∧ testY 1 1 40 = 30 ∧
    testX 1 1 1 = 24 ∧ testY 1 1 1 = 24 := by decide
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.universalExchange
#print axioms Spectrum.History.Counter.suffix
#print axioms Spectrum.History.Counter.allProfiles
#print axioms Spectrum.History.Counter.oneBit
#print axioms Spectrum.History.Counter.maximumExchange
#print axioms Spectrum.History.Counter.reverseMaximum
#print axioms Spectrum.History.Counter.selfPrices
