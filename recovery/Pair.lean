import Std

namespace TwoRoots
variable {R Q X Y : Type}
def Wide (f : R → Q) : Prop := ∃ r s, f r ≠ f s
def Two (f : R → Q) : Prop := ∃ a b, ∀ r, f r = a ∨ f r = b
def Keeps (f g : R → Q) : Prop := ∀ r s, f r = f s → g r = g s

theorem reverse_two {f g : R → Q} (cap : Two f)
    (forward : Keeps f g) (wide : Wide g) : Keeps g f := by
  obtain ⟨a,b,h⟩ := cap
  obtain ⟨r,s,ne⟩ := wide
  intro i j eq
  apply Classical.byContradiction
  intro bad
  have all : ∀ z, f z = f i ∨ f z = f j := by
    intro z
    rcases h z with hz | hz <;> rcases h i with hi | hi <;> rcases h j with hj | hj <;> grind
  have same : ∀ z, g z = g j := by
    intro z
    rcases all z with k | k
    · exact (forward _ _ k).trans eq
    · exact forward _ _ k
  exact ne ((same r).trans (same s).symm)

theorem cross {f g : R → Q} (h : Wide f) (k : Wide g) :
    ∃ r s, f r ≠ f s ∧ g r ≠ g s := by
  obtain ⟨i,j,ne⟩ := h
  obtain ⟨x,y,bad⟩ := k
  by_cases t : g i = g j
  · have aux : ∀ z, g z ≠ g i → ∃ r s, f r ≠ f s ∧ g r ≠ g s := by
      intro z nz
      by_cases h : f z = f i
      · exact ⟨z,j,by grind,by grind⟩
      · exact ⟨z,i,h,nz⟩
    by_cases u : g x = g i
    · exact aux y (by grind)
    · exact aux x u
  · exact ⟨i,j,ne,t⟩

-- Each ordinary slice either starts in at most two states, or transports
-- every equality of the other coordinate back to the empty slice.
theorem select_pair (z : X → Y → R → Q) (e a p : X) (u b q : Y)
    (wide : ∀ x y, Wide (z x y))
    (fx : ∀ x y, Keeps (z x u) (z x y))
    (fy : ∀ x y, Keeps (z e y) (z x y))
    (ax : Two (z a u)) (ay : Two (z e b))
    (rx : ∀ x, x ≠ p → Two (z x u) ∨ ∀ y, Keeps (z x y) (z e y))
    (ry : ∀ y, y ≠ q → Two (z e y) ∨ ∀ x, Keeps (z x y) (z x u)) :
    ∃ r s, ∀ x y, z x y r ≠ z x y s := by
  obtain ⟨r,s,h,g⟩ := cross (wide a b) (wide p q)
  have left : ∀ x, z x u r ≠ z x u s := by
    intro x eq
    have t := reverse_two ay (fy x b) (wide x b)
    exact h (fy a b r s (t r s (fx x b r s eq)))
  have right : ∀ y, z e y r ≠ z e y s := by
    intro y eq
    have t := reverse_two ax (fx a y) (wide a y)
    exact h (fx a b r s (t r s (fy a y r s eq)))
  refine ⟨r,s,?_⟩
  intro x y eq
  by_cases x0 : x = p
  · by_cases y0 : y = q
    · subst x y
      exact g eq
    rcases ry y y0 with lo | hi
    · exact right y (reverse_two lo (fy x y) (wide x y) _ _ eq)
    · exact left x (hi x _ _ eq)
  · rcases rx x x0 with lo | hi
    · exact left x (reverse_two lo (fx x y) (wide x y) _ _ eq)
    · exact right y (hi y _ _ eq)

theorem two_anchor_bounds (E D U F : Nat) (EgeD : D ≤ E)
    (lower : 5 ≤ D) (other : 5 ≤ F) (slots : F ≤ 2*U) (cost : E+D+U ≤ 14) :
    E ≤ 6 ∧ D = 5 := by omega

theorem mixed_bounds (E D C U F : Nat) (order : C ≤ D ∧ D ≤ E)
    (lower : 5 ≤ C) (other : 5 ≤ F) (slots : F ≤ 2*U) (cost : E+D+C+U ≤ 19) :
    E ≤ 6 ∧ D = 5 ∧ C = 5 := by omega

theorem reverse_mixed (E D U F : Nat) (EgeD : D ≤ E)
    (lower : 7 ≤ D) (other : 7 ≤ F) (slots : F ≤ 2*U) (cost : E+D+U ≤ 19) :
    E ≤ 8 ∧ D = 7 := by omega

theorem three_anchor_bounds (E D C U F : Nat) (order : C ≤ D ∧ D ≤ E)
    (lower : 7 ≤ C) (other : 7 ≤ F) (slots : F ≤ 2*U) (cost : E+D+C+U ≤ 27) :
    E ≤ 9 ∧ D ≤ 8 ∧ C = 7 ∧ (E ≤ 8 ∨ D = 7) := by omega

#print axioms reverse_two
#print axioms cross
#print axioms select_pair
#print axioms two_anchor_bounds
#print axioms mixed_bounds
#print axioms reverse_mixed
#print axioms three_anchor_bounds
end TwoRoots
