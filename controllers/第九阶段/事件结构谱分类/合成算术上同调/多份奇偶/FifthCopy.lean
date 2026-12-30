import Std
namespace Spectrum.History.Counter
namespace Spokes

def P (n : Nat) := 2*52^n-51^n

theorem addPair (n : Nat) : P (n+2) = 2704 * P n + 103 * 51^n := by
  have t : 51^n ≤ 52^n := Nat.pow_le_pow_left (by decide) n
  unfold P
  rw [Nat.pow_add, Nat.pow_add 51]
  omega

theorem ratio (n : Nat) (hn : 2 ≤ n) : 200 * 51^n < 194 * 52^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have r := ih h
      rw [Nat.pow_succ, Nat.pow_succ 52]
      omega
    · have : n = 1 := by omega
      subst n
      decide

theorem cut (n : Nat) (hn : 2 ≤ n) : P (n+2) < 2801 * P n := by
  rw [addPair]
  have r := ratio n hn
  unfold P
  omega

/-- Strict against every positive number of disjoint strong pairs from
    dimension five on. No bounded search over dimensions is used. -/
theorem threshold (j n : Nat) (hj : 1 ≤ j) (hn : 5 ≤ n + 2*j) :
    P (n+2*j) < 2801^j * P n := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 5 ≤ n+2*j
    · have c := cut (n+2*j) (by omega)
      have r : P (n+2*j) ≤ 2801^j * P n := by
        by_cases d : 1 ≤ j
        · exact Nat.le_of_lt (ih d h)
        · have : j = 0 := by omega
          subst j
          simp
      rw [show n+2*(j+1)=n+2*j+2 by omega,Nat.pow_succ', Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le c (Nat.mul_le_mul_left _ r)
    · by_cases d : j = 0
      · subst j
        simpa using cut n (by omega)
      · have b : (j=1 ∧ n=1) ∨ (j=1 ∧ n=2) ∨ (j=2 ∧ n=0) := by omega
        rcases b with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

theorem small : 2801 < P 2 ∧ 2801 * P 1 < P 3 ∧
    2801^2 < P 4 ∧ 2801^2 < 2801 * P 2 := by decide

theorem firstBit : P 11 < 2^63 ∧ 2^62 < P 11 ∧
    2^63 < 53^11 ∧ 53^11 < 2^64 ∧ 2801^5*53 < 2^63 := by decide

theorem beyondPair : P 18 < 2^103 ∧ 2^102 < P 18 ∧ 2^103 < 2801^9 ∧
    2801^9 < 2^104 := by decide

theorem starPair (a b : Nat) : (a+1)*(b+1)=a*b+a+b+1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

theorem crossLoss (a b d m : Nat) (h : m ≤ a) (c : d ≤ b) :
    (a+1)*b+(a-m) = (a+1)*(b+1)-(1+m) ∧
    (b+1)*a+(b-d) = (a+1)*(b+1)-(1+d) := by
  rw [starPair, Nat.add_mul, Nat.add_mul, Nat.mul_comm b a]
  omega

theorem fullMasks : 58*58 + 2*58-1 = 59*59-2 ∧ 56*56 + 2*56-7 = 57*57-8 := by decide

end Spokes
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Spokes.addPair
#print axioms Spectrum.History.Counter.Spokes.ratio
#print axioms Spectrum.History.Counter.Spokes.cut
#print axioms Spectrum.History.Counter.Spokes.threshold
#print axioms Spectrum.History.Counter.Spokes.small
#print axioms Spectrum.History.Counter.Spokes.firstBit
#print axioms Spectrum.History.Counter.Spokes.beyondPair
#print axioms Spectrum.History.Counter.Spokes.starPair
#print axioms Spectrum.History.Counter.Spokes.crossLoss
#print axioms Spectrum.History.Counter.Spokes.fullMasks
