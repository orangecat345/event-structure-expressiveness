import Std
namespace Loss
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

def B : Nat → Nat
| 0 => 1
| 1 => 2
| 2 => 3
| 3 => 5
| 4 => 9
| n+5 => 5*B (n+2)

def P : Nat → Nat
| 0 => 1
| 1 => 1
| 2 => 2
| 3 => 3
| 4 => 7
| 5 => 14
| n+6 => B (n+6)

theorem third : ∀ n, 7 ≤ n →
    B (n-1) + B (n-2) + B (n-4) ≥ B n
| 0,h | 1,h | 2,h | 3,h | 4,h | 5,h | 6,h => by omega
| 7,_ | 8,_ | 9,_ => by decide
| n+10,_ => by
    have a := third (n+7) (by omega)
    change B (n+6) + B (n+5) + B (n+3) ≥ B (n+7) at a
    change 5*B (n+6) + 5*B (n+5) + 5*B (n+3) ≥ 5*B (n+7)
    omega

theorem overlap (n : Nat) (h : n≥5) :
    P (n-1)+B (n-2)+B (n-4) ≥ P n := by
  by_cases e : n<7
  · have : n=5 ∨ n=6 := by omega
    rcases this with x|x <;> subst n <;> decide
  · have a : P n=B n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤n by omega)
      rw [Nat.add_comm]; rfl
    have b : P (n-1)=B (n-1) := by
      obtain ⟨m,z⟩ := Nat.exists_eq_add_of_le (show 6≤n-1 by omega)
      rw [z,Nat.add_comm]; rfl
    rw [a,b]; exact third n (by omega)

def bound (n p q r s : Nat) : Bool :=
  -- Compare twice the positive product and the negative product
  -- over a common denominator 4^p 32^q 4^r 128^s.
  let pos := 2*3^p *23^q*2^r*47^s
  let neg := 2^p*16^q*20^s
  let den := 2*4^p*32^q*4^r*128^s
  decide (2^n*pos>(P n-1)*den+2^n*neg)

def visits (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :=
  (List.range (n/2+1)).all fun p =>
  (List.range ((2*n-4*p)/6+1)).all fun q =>
  (List.range ((2*n-4*p-6*q)/11+1)).all fun r =>
  (List.range ((2*n-4*p-6*q-11*r)/16+1)).all fun s =>
  f p q r s

def short (n : Nat) (p q r s : Nat) : Bool :=
  match (n,p,q,r,s) with
  | (6,0,0,1,0) | (6,3,0,0,0) | (7,2,1,0,0) | (8,0,0,0,1) | (8,4,0,0,0) => true
  | _ => false

def small (n : Nat) := visits n (fun p q r s => bound n p q r s != short n p q r s)
def strong (n : Nat) :=
  visits n fun p q r s =>
  let pos := 2*3^p*23^q*2^r*47^s
  let neg := 2^p*16^q*20^s
  let den := 2*4^p*32^q*4^r*128^s
  decide (2^n*pos ≥ B n*den+2^n*neg)

theorem smallCheck : [5,6,7,8].all small = true := by decide
theorem first : [9,10,11,12].all strong = true := by decide
theorem second : [13,14,15,16].all strong = true := by decide
theorem last : [17,18,19].all strong = true := by decide

theorem nextStep (n p q r s : Nat) (n0 : n≥20)
    (m : 4*p+6*q+11*r+16*s ≤ 2*n) :
    (p≥1 ∧ 4*(p-1)+6*q+11*r+16*s ≤ 2*(n-2)) ∨
    (q≥1 ∧ 4*p+6*(q-1)+11*r+16*s ≤ 2*(n-3)) ∨
    (s≥1 ∧ 4*p+6*q+11*r+16*(s-1) ≤ 2*(n-8)) ∨
    (r≥2 ∧ 4*p+6*q+11*(r-2)+16*s ≤ 2*(n-11)) ∨
    (4*p+6*q+11*r+16*s ≤ 2*(n-1)) := by omega

#print axioms third
#print axioms overlap
#print axioms smallCheck
#print axioms first
#print axioms second
#print axioms last
#print axioms nextStep
end Loss
