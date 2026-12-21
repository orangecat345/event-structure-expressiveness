import Std

namespace Grid

-- n is the isolated number of extra codes in one anchored slice.
-- If the residue is one, allowing each shared code to count twice
-- can save at most half a code per slice.
theorem integral (p n e s d : Nat) (den : 2 ≤ p)
    (step : p*n < d) (need : d ≤ p*e+s) :
    n+1 ≤ e+s ∧ 2*(n+1) ≤ 2*e+s+(if d=p*n+1 then 1 else 0) := by
  by_cases z : e ≤ n
  · have slope := Nat.mul_le_mul_right (n-e) den
    rw [Nat.mul_sub,Nat.mul_sub] at slope
    have h := Nat.mul_le_mul_left p z
    split <;> omega
  · split <;> omega

-- E is the number outside the joint grid.  The two sets of exclusive
-- codes are disjoint and a remaining code can be used once by each axis.
theorem square (p E a b s t d : Nat) (den : 2 ≤ p)
    (first : a+b+s ≤ E) (second : a+b+t ≤ E)
    (left : d ≤ p*a+s) (right : d ≤ p*b+t) :
    2*d ≤ p*E := by
  have slack := Nat.mul_le_mul_right (E-(a+b)) den
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_add p] at slack
  have cap := Nat.mul_le_mul_left p (show a+b ≤ E by omega)
  rw [Nat.mul_add] at cap
  omega

-- Separate blocked and unblocked background anchors. Only the latter
-- can draw on the shared outside codes.
theorem integer_total (E a b s t w n u : Nat)
    (first : w+a+b+s ≤ E) (second : w+a+b+t ≤ E)
    (blocked : 2*n ≤ w) (left : u ≤ 2*a+s) (right : u ≤ 2*b+t) :
    2*n+u ≤ E := by omega

#print axioms integral
#print axioms square
#print axioms integer_total
end Grid
