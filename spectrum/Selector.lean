import Std

namespace Selector

-- At an intermediate set of choices, all completions with the same suffix
-- must carry each old colour class into a single full colour class.
theorem project {X Z K V : Type} (old : X → K) (full : X → Z → K)
    (coord : X → V) (suffix : Z → K → K)
    (step : ∀ x z, full x z = suffix z (old x))
    (x : X) (z : Z) :
    ∀ v, (∃ y, old y = old x ∧ coord y = v) →
      ∃ y w, full y w = full x z ∧ coord y = v := by
  rintro v ⟨y,h,e⟩
  exact ⟨y,z,by rw [step, step, h],e⟩

-- Each vertex names one of its two possible partners in the pentagon.
-- Numbering follows the cycle of independent pairs.
def fav (b : List Bool) (i : Nat) :=
  if b[i]?.getD false then (i+1)%5 else (i+4)%5

def pairedCount (b : List Bool) :=
  ((List.range 5).filter fun i => fav b (fav b i) == i).length

theorem pentagon : ∀ a b c d e : Bool, pairedCount [a,b,c,d,e] ≤ 4 := by decide

-- Scaled integer form of d >= 4 e / 7 and 5 d >= (l-1) - 5 l e
-- with l = log2(3), scaled by a common positive denominator.
theorem combine (d e l unit : Nat)
    (first : 4*e ≤ 7*d)
    (second : l*unit ≤ unit + 5*d + 5*l*e) :
    4*l*unit ≤ 4*unit + (20+35*l)*d := by
  have h := Nat.mul_le_mul_left l first
  rw [Nat.mul_left_comm l 4, Nat.mul_left_comm l 7] at h
  rw [Nat.mul_assoc 5] at second
  rw [Nat.mul_assoc 4, Nat.add_mul, Nat.mul_assoc 35]
  omega

theorem powers : 2^4620 < (3:Nat)^2915 ∧
    (1777:Nat)^1400 < 1750^1400 * 2^31 := by decide +kernel

#print axioms project
#print axioms pentagon
#print axioms combine
#print axioms powers
end Selector
