import Std
/- Numerical and local combinatorial implications only.
   Finite enumeration of the actual candidate lists remains external. -/
namespace Crossing
theorem three_min (a b c : Nat) (sorted : a≤b ∧ b≤c)
    (ab : 35≤a+b) (noTwo : a+b+c≤57 → 38≤a+c)
    (narrow : a+b+c=56 → b=18 → a+c=38 → a+b≤36 → False) :
    57 ≤ a+b+c := by
  by_cases h : 57 ≤ a+b+c
  · exact h
  · have g := noTwo (by omega)
    have k : 18≤b := by omega
    exact (narrow (by omega) (by omega) (by omega) (by omega)).elim

theorem overlap (i t : Nat) (size : t=35 ∨ t=36)
    (lb : t+38≤56+i) (ub : i+38≤56) :
    (t=35 ∧ (i=17 ∨ i=18)) ∨ (t=36 ∧ i=18) := by omega

theorem profiles (a b c d : Nat)
    (sorted : a≤b ∧ b≤c ∧ c≤d) (ab : 35≤a+b)
    (three : 57≤a+b+c) (total : a+b+c+d=77) (noTwo : a+b+c≤57 → 38≤a+c) :
    (a=18 ∧ b=19 ∧ c=20 ∧ d=20) ∨
    (a=19 ∧ b=19 ∧ c=19 ∧ d=20) := by omega

theorem twoMixed (ab ac ad : Nat)
    (p : ab≤37) (q : ac≤38) (s : ad≤38)
    (u : ab≤37 → 38≤ac) (v : ab≤37 → 38≤ad) :
    ac = 38 ∧ ad = 38 := by omega

theorem twoEqual (ab ac bc : Nat)
    (small : ab≤38 ∧ ac≤38 ∧ bc≤38)
    (avoid : (38≤ab ∨ 38≤ac) ∧ (38≤ab ∨ 38≤bc) ∧ (38≤ac ∨ 38≤bc)) :
    (ab=38 ∧ ac=38) ∨ (ab=38 ∧ bc=38) ∨ (ac=38 ∧ bc=38) := by omega

/-- A simple point of one projection has two possible owners in another.
A double point has to be split, even if labels are changed. -/
theorem ownership (x y r s : Nat) (small : x≤1 ∧ y≤1 ∧ r≤1 ∧ s≤1)
    (agree : x+y=r+s) :
    (x+y=2 → x=1 ∧ y=1 ∧ r=1 ∧ s=1) ∧
    (x+y=1 → (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)) := by omega

theorem patch {α β : Type} (left right : α → Prop)
    (x y : α → β) (same : ∀ i, left i → right i → x i = y i) :
    ∃ z : α → β, (∀ i, left i → z i = x i) ∧ (∀ i, right i → z i = y i) := by
  classical
  refine ⟨fun i => if left i then x i else y i, ?_, ?_⟩
  · intro i h
    simp [h]
  · intro i h
    by_cases g : left i
    · simp [g, same i g h]
    · simp [g]

theorem obstruction {α β : Type} (matchable : α → β → Prop)
    (compatible : β → β → Prop)
    (disallow : ∀ x y z, matchable x y → matchable x z → y ≠ z → ¬compatible y z)
    (separate : ∀ x y z, matchable x y → matchable x z → compatible y z → y ≠ z) :
    ¬ ∃ x y z, matchable x y ∧ matchable x z ∧ compatible y z := by
  rintro ⟨x,y,z,h,g,k⟩
  exact disallow x y z h g (separate x y z h g k) k

theorem equal_side (b : Nat) (small : b≤20) (cover : 35≤b) : False := by omega

theorem propagation (p : Nat → Nat) (step : ∀ n, 2*p n ≤ p (n+1))
    (base : 78≤p 5) (k : Nat) : 78*2^k ≤ p (5+k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have a := step (5+k)
    rw [← Nat.add_assoc]
    omega

#print axioms three_min
#print axioms overlap
#print axioms profiles
#print axioms twoMixed
#print axioms twoEqual
#print axioms ownership
#print axioms patch
#print axioms obstruction
#print axioms equal_side
#print axioms propagation
end Crossing
