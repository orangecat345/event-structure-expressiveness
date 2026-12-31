import Std

namespace Triple
set_option maxHeartbeats 3000000

def B : Nat → Nat
| 0 => 1
| 1 => 2
| 2 => 3
| 3 => 5
| 4 => 9
| n+5 => 5*B (n+2)

def D : Nat → Nat
| 0 | 1 | 2 | 3 | 4 | 5 => 0
| 6 => 27
| 7 => 46
| 8 => 78
| n+9 => 5*D (n+6)

def C : Nat → Nat
| 0 | 1 => 0
| 2 => 2
| 3 => 4
| 4 => 6
| 5 => 10
| 6 => 18
| n+7 => 5*C (n+4)

def G : Nat → Nat
| 0 | 1 | 2 | 3 => 0
| 4 => 4
| 5 => 7
| 6 => 12
| n+7 => 5*G (n+4)

-- In a three-way matching at n=m+3 a full link leaves two 2-person rows.
def A : Nat → Nat
| 0 | 1 | 2 | 3 => 0
| 4 => 9
| 5 => 15
| 6 => 27
| n+7 => 5*A (n+4)

theorem first : ∀ m, 2 ≤ m → C m ≤ 2*B (m-2)
| 0,h | 1,h => by omega
| 2,_ | 3,_ | 4,_ | 5,_ | 6,_ => by decide
| n+7,_ => by
  have t := first (n+4) (by omega)
  change C (n+4) ≤ 2*B (n+2) at t
  change 5*C (n+4) ≤ 2*(5*B (n+2))
  omega

theorem charged : ∀ m, 4 ≤ m → C m ≤ B (m-1)+B (m-4)
| 0,h | 1,h | 2,h | 3,h => by omega
| 4,_ | 5,_ | 6,_ | 7,_ | 8,_ => by decide
| n+9,_ => by
  have t := charged (n+6) (by omega)
  change C (n+6) ≤ B (n+5) + B (n+2) at t
  change 5*C (n+6) ≤ 5*B (n+5)+5*B (n+2)
  omega

theorem second : ∀ m, 4 ≤ m → G m ≤ 2*C (m-2)
| 0,h | 1,h | 2,h | 3,h => by omega
| 4,_ | 5,_ | 6,_ | 7,_ | 8,_ => by decide
| n+9,_ => by
  have t := second (n+6) (by omega)
  change G (n+6) ≤ 2*C (n+4) at t
  change 5*G (n+6) ≤ 2*(5*C (n+4))
  omega

theorem isolated : ∀ m, 6 ≤ m → G m ≤ C (m-1)+C (m-4)
| 0,h | 1,h | 2,h | 3,h | 4,h | 5,h => by omega
| 6,_ | 7,_ | 8,_ | 9,_ | 10,_ => by decide
| n+11,_ => by
  have t := isolated (n+8) (by omega)
  change G (n+8) ≤ C (n+7)+C (n+4) at t
  change 5*G (n+8) ≤ 5*C (n+7)+5*C (n+4)
  omega

theorem cross : ∀ m, 5 ≤ m → G m ≤ B (m-2)+2*B (m-5)
| 0,h | 1,h | 2,h | 3,h | 4,h => by omega
| 5,_ | 6,_ | 7,_ | 8,_ | 9,_ => by decide
| n+10,_ => by
  have t := cross (n+7) (by omega)
  change G (n+7) ≤ B (n+5)+2*B (n+2) at t
  change 5*G (n+7) ≤ 5*B (n+5)+2*(5*B (n+2))
  omega

theorem matching : ∀ n, 7 ≤ n →
    D n = D (n-1)+A (n-3)+C (n-3)+G (n-3)
| 0,h | 1,h | 2,h | 3,h | 4,h | 5,h | 6,h => by omega
| 7,_ | 8,_ | 9,_ => by decide
| n+10,_ => by
  have t := matching (n+7) (by omega)
  change D (n+7) = D (n+6)+A (n+4)+C (n+4)+G (n+4) at t
  change 5*D (n+7) = 5*D (n+6)+5*A (n+4)+5*C (n+4)+5*G (n+4)
  omega

theorem others : ∀ n, 7 ≤ n →
    D n ≤ D (n-1)+B (n-2)+B (n-4) ∧
    D n ≤ D (n-1)+7*B (n-5) ∧ D n ≤ D (n-1)+4*B (n-4)
| 0,h | 1,h | 2,h | 3,h | 4,h | 5,h | 6,h => by omega
| 7,_ | 8,_ | 9,_ => by decide
| n+10,_ => by
  have t := others (n+7) (by omega)
  change D (n+7) ≤ D (n+6)+B (n+5)+B (n+3) ∧
       D (n+7) ≤ D (n+6)+7*B (n+2) ∧ D (n+7) ≤ D (n+6)+4*B (n+3) at t
  change 5*D (n+7) ≤ 5*D (n+6)+5*B (n+5)+5*B (n+3) ∧
      5*D (n+7) ≤ 5*D (n+6)+7*(5*B (n+2)) ∧ 5*D (n+7) ≤ 5*D (n+6)+4*(5*B (n+3))
  omega

theorem next : ∀ n, 6 ≤ n →
    D (n+1) ≤ 2*D n ∧ D (n+2) ≤ 3*D n ∧
    4*D (n+3) ≤ 23*D n ∧ D (n+8) ≤ 94*D n ∧ D (n+11) ≤ 512*D n
| 0,h | 1,h | 2,h | 3,h | 4,h | 5,h => by omega
| 6,_ | 7,_ | 8,_ => by decide
| n+9,_ => by
  have t := next (n+6) (by omega)
  change D (n+7) ≤ 2*D (n+6) ∧ D (n+8) ≤ 3*D (n+6) ∧
    4*D (n+9) ≤ 23*D (n+6) ∧ D (n+14) ≤ 94*D (n+6) ∧ D (n+17) ≤ 512*D (n+6) at t
  change 5*D (n+7) ≤ 2*(5*D (n+6)) ∧ 5*D (n+8) ≤ 3*(5*D (n+6)) ∧
    4*(5*D (n+9)) ≤ 23*(5*D (n+6)) ∧ 5*D (n+14) ≤ 94*(5*D (n+6)) ∧ 5*D (n+17) ≤ 512*(5*D (n+6))
  omega

#print axioms first
#print axioms charged
#print axioms second
#print axioms isolated
#print axioms cross
#print axioms matching
#print axioms others
#print axioms next
end Triple
