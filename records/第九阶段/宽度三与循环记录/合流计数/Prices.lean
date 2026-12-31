import Std
/- Integer part of the two-writer bound. Definitions are by strides of two
   so the proof has no dependence on a finite precomputed threshold table. -/
namespace Prices
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def H : Nat → Nat
| 0 => 1
| 1 => 2
| n+2 => 3*H n

def D : Nat → Nat
| 0 => 1
| 1 => 1
| n+2 => 2*D n

def P (n : Nat) := min (2^(n-1)) (H n)
def G (m : Nat) := 2*H m-D m
def openFee (b m : Nat) := 2^m+(2^(b-1)-1)*G m

theorem pos : ∀ n, 1 ≤ H n
| 0 => by decide
| 1 => by decide
| n+2 => by rw [H]; have := pos n; omega

theorem adjacent : ∀ n, H (n+1) ≤ 2*H n
| 0 => by decide
| 1 => by decide
| n+2 => by
  change 3 * H (n+1) ≤ 2 * (3 * H n)
  have := adjacent n
  omega

theorem submul : ∀ n m, H (n+m) ≤ H n * H m
| 0,m => by simp [H]
| 1,m => by rw [Nat.add_comm]; exact adjacent m
| n+2,m => by
    rw [show n+2+m=n+m+2 by omega,H,H,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (submul n m)

theorem bit : ∀ n, H n ≤ 2^n
| 0 => by decide
| n+1 => by
    have i := adjacent n
    have j := bit n
    rw [Nat.pow_succ]
    omega

theorem closed (n : Nat) : H (n+2) ≤ 3*2^n := by
  rw [H]
  exact Nat.mul_le_mul_left _ (bit n)

theorem bitStrict (n : Nat) : H (n+2) < 2^(n+2) := by
  have a := closed n
  have b := pos (n+2)
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

theorem noLargeTriple (n : Nat) : H (n+4) < 3*2^(n+2) := by
  rw [H]
  have := bitStrict n
  omega

theorem phase : ∀ n, H (n+6) < 2^(n+5)
| 0 => by decide
| 1 => by decide
| n+2 => by
    have j := phase n
    change 3 * H (n+6) < 2^(n+5+2)
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem small : ∀ n, n ≤ 4 → 2^n < H (n+1) := by
  intro n h
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _+5 => omega

theorem bigShare : ∀ m, 16*H (m+4) ≤ 9*2^(m+4) ∧ 9*D (m+4) ≤ 4*H (m+4)
| 0 => by decide
| 1 => by decide
| m+2 => by
    have a := bigShare m
    change 16*(3*H (m+4)) ≤ 9*2^(m+4+2) ∧ 9*(2*D (m+4)) ≤ 4*(3*H (m+4))
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem blockFee : ∀ b, 9*H (b+2) < 14*2^(b+1)+2
| 0 => by decide
| 1 => by decide
| b+2 => by
    have a := blockFee b
    change 9*(3*H (b+2)) < 14*2^(b+1+2)+2
    have u := Nat.two_pow_pos (b+1)
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem largeRegion (b m : Nat) :
    H (b+2+(m+4)) < openFee (b+2) (m+4) := by
  have u := bigShare m
  have s := submul (b+2) (m+4)
  have q := blockFee b
  have p := pos (m+4)
  have r : 14*H (m+4) ≤ 9*G (m+4) := by unfold G; omega
  have a := Nat.mul_lt_mul_of_pos_right q p
  have z := Nat.mul_le_mul_left (2^(b+1)-1) r
  have e := Nat.two_pow_pos (b+1)
  have ee : H (m+4) ≤ 2^(b+1)*H (m+4) := by
    simpa using Nat.mul_le_mul_right (H (m+4)) (show 1 ≤ 2^(b+1) from e)
  have A : (14*2^(b+1)+2)*H (m+4) =
      16*H (m+4)+(2^(b+1)-1)*(14*H (m+4)) := by
    rw [Nat.mul_left_comm _ 14, ←Nat.mul_assoc,Nat.mul_sub_left_distrib, Nat.mul_one,
        Nat.add_mul, Nat.mul_assoc, Nat.sub_mul, Nat.mul_assoc 14]
    omega
  rw [A, Nat.mul_assoc] at a
  rw [Nat.mul_left_comm _ 9] at z
  change H (b+2+(m+4)) < 2^(m+4)+(2^(b+1)-1)*G (m+4)
  omega

theorem basicRegion (b m : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (easy : b=1 ∨ m≤3) :
    2^(b+m-1) ≤ openFee b m := by
  unfold openFee
  rw [show b+m-1=(b-1)+m by omega,Nat.pow_add]
  rcases easy with a|a
  · subst b; simp
  have g : 2^m ≤ G m := by
    match m with
    | 0 => omega
    | 1 | 2 | 3 => decide
    | _+4 => omega
  have w := Nat.mul_le_mul_left (2^(b-1)-1) g
  have s : 1 ≤ 2^(b-1) := Nat.two_pow_pos _
  have a' := Nat.mul_le_mul_right (2^m) s
  rw [Nat.sub_mul,Nat.one_mul] at w
  omega

theorem openBound (b m : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    P (b+m) ≤ openFee b m := by
  unfold P
  by_cases easy : b=1 ∨ m≤3
  · exact Nat.le_trans (Nat.min_le_left _ _) (basicRegion b m hb hm easy)
  obtain ⟨i,hi⟩ : ∃ i, b=i+2 := ⟨b-2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, m=j+4 := ⟨m-4,by omega⟩
  rw [hi,hj]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_lt (largeRegion i j))

theorem properStrict (b m : Nat) (hb : 1 ≤ b) (hm : 1 ≤ m) (hn : 3 ≤ b+m) :
    P (b+m) < openFee b m + (m-1) := by
  by_cases h : m = 1
  · subst m
    obtain ⟨j,r⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
    rw [r]
    have v : P (j+2+1) ≤ 2^(j+2) := Nat.min_le_left _ _
    have h1 : G 1 = 3 := by decide
    have g := Nat.two_pow_pos j
    unfold openFee
    rw [h1]
    rw [Nat.pow_succ,Nat.pow_succ] at v
    change P (j+2+1) < 2+ (2^(j+1)-1)*3 + 0
    rw [Nat.pow_succ]
    omega
  · have a := openBound b m hb hm
    omega

#print axioms properStrict
#print axioms submul
#print axioms closed
#print axioms bitStrict
#print axioms noLargeTriple
#print axioms phase
#print axioms small
#print axioms largeRegion
#print axioms basicRegion
#print axioms openBound
end Prices
