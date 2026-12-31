import Std
namespace Swap
set_option maxHeartbeats 800000

/- Price and dimension checks. No floating point constants are used. -/

theorem transfer (mj mk cj ck : Nat) (pos : 0<cj)
    (can : mj*ck ≤ mk*cj) : mj*ck < (mk+1)*cj := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem leastThree (a b c : Nat) (ab : a+b ≥ 35) (u : a ≤ b) (v : b ≤ c) :
    a+b+c ≥ 53 := by omega

theorem layerBound (a b c d : Nat) (ab : a+b ≥ 35)
    (u : a ≤ b) (v : b ≤ c) (w : c ≤ d) (sum : a+b+c+d ≤ 86) :
    10 ≤ a ∧ 4*a ≤ 86 ∧ 53+d ≤ 86 := by omega

theorem ratios (n : Nat) (h : 2 ≤ n) :
    let a := (n+1)/2
    let c := n/6
    let b := n-a-c
    a≥b ∧ b>0 ∧ 2*c ≤ b ∧ 3*b ≤ 2*(a+1) := by
  dsimp
  omega

theorem greedy (n x y z : Nat) (hx : n ≤ 2*x)
    (hy : 2*(n-x) ≤ 3*y) (eq : x+y+z=n) :
    x ≥ (n+1)/2 ∧ z ≤ n/6 := by omega

theorem nonmultiplicative : 7^3 < (432:Nat) ∧ 6^6 = 432*3^3*2^2 := by decide

theorem pairPrice :
    4*1*3 + 6*2*2 = 36 ∧ 6*2 + 3*5 = 27 ∧ 36*6=27*8 ∧
    3+3+2 ≥ 8 ∧ 3+3*2 ≥ 8 ∧ 4*2 ≥ 8 ∧ 3*2=6 ∧ 2+2*5=2*6 := by decide

theorem forty (l : Nat) (low : 19590748675898400 ≤ l)
    (high : l ≤ 34543415518614110) : 2^54 < l ∧ l ≤ 2^55 := by
  have a : 2^54 < (19590748675898400:Nat) := by decide
  have b : 34543415518614110 ≤ (2:Nat)^55 := by decide
  omega

theorem free_lower (l : Nat) (h : 35 * 2^36 ≤ l) : 2^41 < l := by
  have k : 2^41 < (35:Nat)*2^36 := by decide
  omega

theorem free_upper : 3^40 * 2^50 < (5:Nat)^50 ∧ 51 * 2^40 < 2^46 := by decide

#print axioms transfer
#print axioms leastThree
#print axioms layerBound
#print axioms ratios
#print axioms greedy
#print axioms nonmultiplicative
#print axioms pairPrice
#print axioms forty
#print axioms free_lower
#print axioms free_upper
end Swap
