import Std
namespace Spectrum.History.Counter

namespace TwoCover

/-- One-mark and two-mark nonisolated counts, grouped respectively
    by the unique present and the unique missing marker. -/
theorem six {a b c x y z r : Nat}
    (l : x+b+c ≤ 3) (m : y+a+c ≤ 3) (h : z+a+b ≤ 3)
    (budget : 2*(a+b+c)+x+y+z+r ≤ 9)
    (partners : x+y+z ≤ 2*r+(if a=0 then 0 else x)+
                     (if b=0 then 0 else y)+(if c=0 then 0 else z)) :
    a+b+c+x+y+z ≤ 6 := by
  split at partners <;> split at partners <;> split at partners <;> omega

def price (t u p s v w : Int) : Int :=
  50*((40-p-s)*(40-v-w) +
  (t+2+p)*(56-u+w)+(u+2+v)*(56-t+s)-(t+2+p)*(u+2+v)+
  (8-t+s)*(50+u+v)+(8-u+w)*(50+t+p)-(8-t+s)*(8-u+w)-16)
  +20*(80-p-s-v-w)

theorem expansion (t u p s v w : Int) :
    price t u p s v w =
      131300+300*(3-t)*(u-3)+180*(p+s+v+w)+
      150*((6-u+w)*p+(u+v)*s+(6-t)*v+t*w) := by
  unfold price
  grind

theorem opposite {t u p s v w : Int} (t0 : 0 ≤ t) (t3 : t ≤ 3) (u3 : 3 ≤ u) (u6 : u ≤ 6)
    (p0 : 0 ≤ p) (s0 : 0 ≤ s) (v0 : 0 ≤ v) (w0 : 0 ≤ w) :
    131300+180*(p+s+v+w) ≤ price t u p s v w := by
  rw [expansion]
  have a := Int.mul_nonneg (show 0 ≤ 3-t by omega) (show 0 ≤ u-3 by omega)
  have b := Int.mul_nonneg (show 0 ≤ 6-u+w by omega) p0
  have c := Int.mul_nonneg (show 0 ≤ u+v by omega) s0
  have d := Int.mul_nonneg (show 0 ≤ 6-t by omega) v0
  have e := Int.mul_nonneg t0 w0
  rw [Int.mul_assoc]
  omega

theorem product_expansion (r s a b x y : Int) :
    (r-a-b)*(s-x-y)+52*(a+b+x+y)-a*x-b*y =
    r*s+a*y+b*x+(a+b)*(52-s)+(x+y)*(52-r) := by grind

theorem product_price {r s a b x y : Int}
    (r1 : 51 ≤ r) (r2 : r ≤ 52) (s1 : 51 ≤ s) (s2 : s ≤ 52)
    (a1 : 1 ≤ a) (b1 : 1 ≤ b) (x1 : 1 ≤ x) (y1 : 1 ≤ y) :
    2607 ≤ (r-a-b)*(s-x-y)+52*(a+b+x+y)-a*x-b*y := by
  rw [product_expansion]
  have t := Int.mul_nonneg (show 0 ≤ r-51 by omega) (show 0 ≤ s-51 by omega)
  have u := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ y-1 by omega)
  have v := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ x-1 by omega)
  have w := Int.mul_nonneg (show 0 ≤ a+b-2 by omega) (show 0 ≤ 52-s by omega)
  have z := Int.mul_nonneg (show 0 ≤ x+y-2 by omega) (show 0 ≤ 52-r by omega)
  grind

theorem high {m z : Nat} (large : m ≥ 53) (full : 144 ≤ 2*m+z) :
    2779 ≤ 51*m+2*z := by omega

theorem cross {n a b fee : Nat} (join : a+b ≥ n)
    (charge : 104*n+156*a+206*b ≤ fee) : 260*n ≤ fee := by omega

theorem two_axes {n : Nat} (h : 51*50 ≤ n ∨ 40*50+10*53 ≤ n) :
    2530 ≤ n := by omega

theorem restricted_pair {n : Nat} (h : 52*50 ≤ n ∨ 45*51+6*50 ≤ n) :
    2595 ≤ n := by omega

theorem end_cases {n : Nat} (h :
    53*50^2 ≤ n ∨ 40*2530+12*50^2 ≤ n ∨ 131300 ≤ n ∨
    21*2550+10*2704+18*2530+2*2500 ≤ n ∨ 45*2595+6*2500 ≤ n ∨
    21*2607+19*2595+10*2704 ≤ n ∨ 40*2595+10*2704+260 ≤ n) :
    131092 ≤ n := by omega

theorem bit_limit {cost : Nat → Nat} (low : 131092 ≤ cost 2)
    (upper : cost 3 ≤ 2516*52)
    (monotone : ∀ a b, a ≤ b → cost b ≤ cost a) :
    ∀ w : Nat, cost w ≤ 2^17 ↔ 3 ≤ w := by
  intro w
  constructor
  · intro h
    by_cases c : w ≤ 2
    · have := monotone _ _ c
      omega
    · omega
  · intro h
    have := monotone _ _ h
    omega

end TwoCover
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.TwoCover.six
#print axioms Spectrum.History.Counter.TwoCover.expansion
#print axioms Spectrum.History.Counter.TwoCover.opposite
#print axioms Spectrum.History.Counter.TwoCover.product_expansion
#print axioms Spectrum.History.Counter.TwoCover.product_price
#print axioms Spectrum.History.Counter.TwoCover.high
#print axioms Spectrum.History.Counter.TwoCover.cross
#print axioms Spectrum.History.Counter.TwoCover.two_axes
#print axioms Spectrum.History.Counter.TwoCover.restricted_pair
#print axioms Spectrum.History.Counter.TwoCover.end_cases
#print axioms Spectrum.History.Counter.TwoCover.bit_limit
