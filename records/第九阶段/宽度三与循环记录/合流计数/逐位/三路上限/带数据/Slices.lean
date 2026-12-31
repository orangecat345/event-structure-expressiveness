import Std

namespace GuardedPrice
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

/- The shift by 3 applies at offsets 2,4,4,6 for B,C,G,D.
   We align the arguments left to right to keep the recursion readable. -/

def one (n : Nat) : Prop :=
  C (n+6) ≤ 2*B (n+4) ∧
  C (n+6) ≤ B (n+5)+B (n+2) ∧
  C (n+6) ≤ B (n+4)+B (n+1)+3*B (n+2) ∧
  C (n+6) ≤ B (n+4)+B (n+1)+4*B (n+1)

/-- n=m−5. The last three alternatives require at least one or two
interior points and are checked separately. -/
def two (n : Nat) : Prop :=
  G (n+6) ≤ C (n+5)+C (n+2) ∧
  G (n+6) ≤ B (n+4)+2*B (n+1) ∧
  G (n+6) ≤ G (n+5)+3*C (n+2) ∧
  G (n+6) ≤ G (n+5)+3*B (n+1)

def common (n : Nat) : Prop :=
  G (n+7) ≤ G (n+6)+9*B n

def last (n : Nat) : Prop :=
  G (n+8) ≤ G (n+7)+16*B n ∧
  G (n+8) ≤ G (n+7)+3*(4*B n)+6*B (n-1) ∧
  G (n+8) ≤ G (n+7)+3*(3*B (n+1))+6*B (n-1)

theorem first : ∀ n, one n
| 0 | 1 | 2 | 3 => by unfold one; decide
| n+4 => by
  have h := first (n+1)
  unfold one at *
  change 5*C (n+7) ≤ 2*(5*B (n+5)) ∧
    5*C (n+7) ≤ 5*B (n+6)+5*B (n+3) ∧
    5*C (n+7) ≤ 5*B (n+5)+5*B (n+2)+3*(5*B (n+3)) ∧
    5*C (n+7) ≤ 5*B (n+5)+5*B (n+2)+4*(5*B (n+2))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  omega

theorem second : ∀ n, two n
| 0 | 1 | 2 | 3 | 4 => by unfold two; decide
| n+5 => by
  have h := second (n+2)
  unfold two at *
  change 5*G (n+8) ≤ 5*C (n+7)+5*C (n+4) ∧
    5*G (n+8) ≤ 5*B (n+6)+2*(5*B (n+3)) ∧
    5*G (n+8) ≤ 5*G (n+7)+3*(5*C (n+4)) ∧
    5*G (n+8) ≤ 5*G (n+7)+3*(5*B (n+3))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  omega

theorem shared : ∀ n, common n
| 0 | 1 | 2 | 3 | 4 => by unfold common; decide
| n+5 => by
  have h := shared (n+2)
  unfold common at *
  change 5*G (n+9) ≤ 5*G (n+8)+9*(5*B (n+2))
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  omega

theorem endcases : ∀ n, last n
| 0 | 1 | 2 | 3 | 4 | 5 => by unfold last; decide
| n+6 => by
  have h := endcases (n+3)
  unfold last at *
  change 5*G (n+11) ≤ 5*G (n+10)+16*(5*B (n+3)) ∧
    5*G (n+11) ≤ 5*G (n+10)+3*(4*(5*B (n+3)))+6*(5*B (n+2)) ∧
    5*G (n+11) ≤ 5*G (n+10)+3*(3*(5*B (n+4)))+6*(5*B (n+2))
  simp only [Nat.add_assoc, Nat.reduceAdd, show n+3-1=n+2 by omega] at h
  omega

def star (n : Nat) := B (n+2)+B n+C n+G n
theorem sharp (u : Nat) :
  star (3*u+6) = 130*5^u ∧
  star (3*u+7) = 220*5^u ∧
  star (3*u+8) = 385*5^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    have step : ∀ n, star (n+7)=5*star (n+4) := by
      intro n
      unfold star
      change 5*B (n+6)+5*B (n+4)+5*C (n+4)+5*G (n+4) =
         5*(B (n+6)+B (n+4)+C (n+4)+G (n+4))
      omega
    rw [Nat.mul_succ,Nat.pow_succ]
    have a:=step (3*u+2)
    have b:=step (3*u+3)
    have c:=step (3*u+4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at a b c ⊢
    omega

theorem joined (n : Nat) :
    5*B (3*n+7) ≤ star (3*n+5)+2*D (3*n+6) +
      5*B (3*n+4) + (C (3*n+6)+2*C (3*n+4)) +
      (G (3*n+6)+2*G (3*n+4)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a:=sharp n
    -- At zero the smaller high case has only the simple branches.
    cases n with
    | zero => decide
    | succ v =>
      rw [Nat.mul_succ] at ih
      rw [Nat.mul_succ, Nat.mul_succ]
      change 5*(5*B (3*v+10)) ≤ star (3*v+11)+2*(5*D (3*v+9)) +
         5*(5*B (3*v+7)) + (5*C (3*v+9)+2*(5*C (3*v+7))) +
         (5*G (3*v+9)+2*(5*G (3*v+7)))
      rw [Nat.mul_succ] at a
      rw [Nat.pow_succ] at a
      have c := sharp v
      simp only [Nat.add_assoc, Nat.reduceAdd] at a ih
      omega

def partialCase (n : Nat) : Prop :=
  G (n+6) ≤ G (n+5)+2*(3*B n)+B (n-1) ∧
  G (n+6) ≤ G (n+5)+2*(4*B (n-1))+B (n-1)
theorem partialCharge : ∀ n, partialCase n
| 0 | 1 | 2 | 3 | 4 | 5 => by unfold partialCase; decide
| n+6 => by
  have h := partialCharge (n+3)
  unfold partialCase at *
  change 5*G (n+9) ≤ 5*G (n+8)+2*(3*(5*B (n+3)))+5*B (n+2) ∧
    5*G (n+9) ≤ 5*G (n+8)+2*(4*(5*B (n+2)))+5*B (n+2)
  simp only [Nat.add_assoc, Nat.reduceAdd, show n+3-1=n+2 by omega] at h
  omega

#print axioms partialCharge
#print axioms first
#print axioms second
#print axioms shared
#print axioms endcases
#print axioms sharp
#print axioms joined
end GuardedPrice
