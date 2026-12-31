import Std

/- The combinatorial inequalities are proved in the accompanying text.
   This file verifies the decomposition of the stored symbols and the
   all-n lower envelope conditional on those inequalities. -/
namespace Charge

set_option maxHeartbeats 3000000

/-- The alphabet consists of a reset symbol and s further symbols. -/
inductive Datum (s : Nat)
| zero
| extra (i : Fin s)

variable {A : Type} (Loaded : A → Prop) {s : Nat}
def allowed (x : A × Datum s) : Prop :=
  match x.2 with
  | .zero => True
  | .extra _ => Loaded x.1
abbrev Reach (s : Nat) := {x : A × Datum s // allowed Loaded x}
abbrev Bill (s : Nat) := A ⊕ ({a : A // Loaded a} × Fin s)

def encode (x : Reach Loaded s) : Bill Loaded s :=
  match x with
  | ⟨(a,.zero),_⟩ => .inl a
  | ⟨(a,.extra i),h⟩ => .inr (⟨a,h⟩,i)
def decode (x : Bill Loaded s) : Reach Loaded s :=
  match x with
  | .inl a => ⟨(a,.zero), trivial⟩
  | .inr (a,i) => ⟨(a.val,.extra i),a.property⟩

theorem unbill (x : Reach Loaded s) : decode Loaded (encode Loaded x) = x := by
  rcases x with ⟨⟨a, _ | i⟩, h⟩ <;> rfl

theorem rebill (x : Bill Loaded s) : encode Loaded (decode Loaded x) = x := by
  rcases x with a|⟨⟨a,h⟩,i⟩ <;> rfl

def B : Nat → Nat
| 0 => 1
| 1 => 2
| 2 => 3
| 3 => 5
| 4 => 9
| n+5 => 5*B (n+2)

def full (n : Nat) : Prop := B (n+1) = 3 * B (n-1)
def pair (n : Nat) : Prop :=
  2 ≤ n ∧ B n = 3 * B (n-2) ∧ B (n+1) = 5 * B (n-2) ∧
  5 * B (n-1) = 9 * B (n-2)

theorem pattern : ∀ n, 1 ≤ n → n ≠ 2 → full n ∨ pair n
| 0,h,_ => by omega
| 1,_,_ => by left; rfl
| 2,_,h => by omega
| 3,_,_ | 4,_,_ => by left; rfl
| 5,_,_ => by right; unfold pair; decide
| 6,_,_ => by left; rfl
| n+7,_,_ => by
  have z := pattern (n+4) (by omega) (by omega)
  unfold full pair at *
  change (B (n+5) = 3*B (n+3)) ∨
     (2 ≤ n+4 ∧ B (n+4) = 3*B (n+2) ∧ B (n+5) = 5*B (n+2) ∧
      5 * B (n+3) = 9 * B (n+2)) at z
  change (5 * B (n+5) = 3 * (5*B (n+3))) ∨
     (2 ≤ n+7 ∧ 5*B (n+4) = 3*(5*B (n+2)) ∧ 5*B (n+5) = 5*(5*B (n+2)) ∧
      5*(5*B (n+3)) = 9*(5*B (n+2)))
  omega

theorem split : ∀ n, 1 ≤ n →
    ∃ b, 1 ≤ b ∧ b ≤ n ∧ b ≤ 3 ∧ B n = (2^(b-1)+1)*B (n-b)
| 0,h => by omega
| 1,_ => by exact ⟨1, by decide⟩
| 2,_ => by exact ⟨2, by decide⟩
| 3,_ => by exact ⟨3, by decide⟩
| 4,_ => by exact ⟨2, by decide⟩
| n+5,_ => by
  refine ⟨3,by decide,by omega,by decide,?_⟩
  rfl

def H (n K R : Nat) : Prop :=
  B n ≤ K ∧ B (n-1) ≤ R ∧ B (n+1) ≤ K+R ∧
  (n ≠ 2 → 5 * B (n-1) ≤ K+3*R)

def candidate (n b s : Nat) : Nat :=
  (2^(b-1)+1)*B (n-b) + s * (2^(b-1)*B (n-b))

theorem private_fee {n K R s : Nat} (h : H n K R) (v : full n)
    (a : 1 ≤ s) : candidate n 1 s ≤ K + s * R := by
  unfold full at v
  rcases h with ⟨_,r,w,_⟩
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le a
  subst s
  have t := Nat.mul_le_mul_left u r
  simp only [candidate, Nat.add_mul, Nat.one_mul, Nat.sub_self, Nat.pow_zero]
  omega

theorem huge_fee {n K R s : Nat} (h : H n K R) (v : n ≠ 2)
    (a : 3 ≤ s) : candidate n 1 s ≤ K + s * R := by
  rcases h with ⟨_,r,_,u⟩
  have w := u v
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le a
  subst s
  have g := Nat.mul_le_mul_left t r
  simp only [candidate,Nat.add_mul,Nat.one_mul,Nat.sub_self,Nat.pow_zero]
  omega

theorem middle_fee {n K R s : Nat} (h : H n K R) (v : pair n)
    (u : n ≠ 2) (a : 1 ≤ s) (b : s ≤ 2) :
    candidate n 2 s ≤ K + s * R := by
  rcases h with ⟨_,_,w,t⟩
  have f := t u
  unfold pair at v
  have z : s = 1 ∨ s = 2 := by omega
  rcases z with rfl|rfl <;> unfold candidate <;>
      change (2+1)*B (n-2) + _ * (2*B (n-2)) ≤ K + _ * R <;> omega

theorem double_fee {K R s : Nat} (h : H 2 K R) :
    candidate 2 2 s ≤ K + s * R := by
  rcases h with ⟨a,b,_⟩
  change 3 ≤ K at a
  change 2 ≤ R at b
  change 3 + s*2 ≤ K + s*R
  exact Nat.add_le_add a (Nat.mul_le_mul_left s b)

theorem envelope {n K R s : Nat} (pos : 1 ≤ n) (h : H n K R) :
    ∃ b, 1 ≤ b ∧ b ≤ n ∧ b ≤ 3 ∧ candidate n b s ≤ K + s * R := by
  by_cases u : n=2
  · subst n; exact ⟨2,by decide,by decide,by decide,double_fee h⟩
  by_cases z : s=0
  · subst s
    obtain ⟨b,c,d,e,f⟩ := split n pos
    refine ⟨b,c,d,e,?_⟩
    simpa only [candidate,Nat.zero_mul,Nat.add_zero,← f] using h.1
  rcases pattern n pos u with v|v
  · exact ⟨1,by decide,pos,by decide,private_fee h v (by omega)⟩
  by_cases sm : s≤2
  · exact ⟨2,by decide,v.1,by decide,middle_fee h v u (by omega) sm⟩
  · exact ⟨1,by decide,pos,by decide,huge_fee h u (by omega)⟩

#print axioms unbill
#print axioms rebill
#print axioms pattern
#print axioms split
#print axioms private_fee
#print axioms huge_fee
#print axioms middle_fee
#print axioms double_fee
#print axioms envelope
end Charge
