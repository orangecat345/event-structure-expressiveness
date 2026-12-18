import Std

namespace BranchCost

-- A and B can each include both a stored prefix label and an observed bit.
-- The later event identifies its own vertex. No inverse map is assumed.
variable {X Y A B C : Type}

theorem factor (f : X → A) (g : Y → B) (z : X → Y → C) (fallback : C) :
    (∃ (right : A → Y → C) (left : X → B → C),
       ∀ x y, right (f x) y = z x y ∧ left x (g y) = z x y) ↔
    (∃ joint : A → B → C, ∀ x y, joint (f x) (g y) = z x y) := by
  classical
  constructor
  · rintro ⟨right, left, agree⟩
    refine ⟨fun a b => if h : ∃ x, f x = a then left h.choose b else fallback, ?_⟩
    intro x y
    have h : ∃ v, f v = f x := ⟨x,rfl⟩
    simp only [dite_eq_left h]
    rw [ (agree h.choose y).2, ← (agree h.choose y).1,
        h.choose_spec, (agree x y).1]
  · rintro ⟨joint,h⟩
    exact ⟨fun a y => joint a (g y), fun x b => joint (f x) b,fun x y => ⟨h x y,h x y⟩⟩

-- Every pair with both vertex labels recoverable saves at most one code.
-- The maximum net saving is attained at a corner, including the no-saving case.
theorem corner (a b p q l r : Nat) (ha : a ≤ p) (hb : b ≤ q) :
    a*b ≤ l*a + r*b + (p*q - (l*p+r*q)) := by
  by_cases t : b ≤ l
  · have := Nat.mul_le_mul_left a t
    rw [Nat.mul_comm a l] at this
    omega
  by_cases s : p ≤ r
  · have := Nat.mul_le_mul_right b (Nat.le_trans ha s)
    omega
  have h₁ := Nat.mul_le_mul_right (b-l) ha
  have h₂ := Nat.mul_le_mul_left (p-r) hb
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm a l, Nat.mul_comm p l] at h₁
  rw [Nat.sub_mul, Nat.sub_mul] at h₂
  omega

-- Conditional on the disjoint sector bounds, combine them without subtraction
-- on the lower-bound side. x=2 for the unconstrained sector and x=3 for width 1.
theorem combine (k a b p q l r x extra : Nat)
    (ha : a ≤ p) (hb : b ≤ q)
    (sectors : (1+x)*(1+x) + extra + 3*(p+q) + 3*x*(p+q) +
                  9*p*q + l*a + r*b ≤ k + a*b) :
    (3*p+1+x)*(3*q+1+x) + extra ≤ k + (p*q - (l*p+r*q)) := by
  have h := corner a b p q l r ha hb
  have eq : (3*p+1+x)*(3*q+1+x) =
      (1+x)*(1+x) + 3*(p+q) + 3*x*(p+q) + 9*p*q := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]
    <;> omega
  rw [eq]
  omega

-- A width <= 3 counterexample below 12 in the root/X sector must have
-- binary boundaries and exactly six interior labels.
theorem boundary (left right interior : Nat) (hl : 2 ≤ left) (hr : 2 ≤ right)
    (hi : 6 ≤ interior) (small : 1+left+right+interior < 12) :
    left=2 ∧ right=2 ∧ interior=6 := by omega

#print axioms factor
#print axioms corner
#print axioms combine
#print axioms boundary
end BranchCost
