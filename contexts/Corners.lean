import Std
namespace Corner
variable {X Q : Type}

-- A copied contact on an edge gives U x = V y, W x = U y. In the
-- projection version W x = T y as well.
theorem three (u v w : X → Q) (x y z : X)
    (left : w x = u y) (right : u y = v z)
    (falseProbe : w x ≠ v z) : False :=
  falseProbe (left.trans right)

theorem four (u v w t : X → Q) (x y a b : X)
    (left : w x = u y) (extra : w x = t y)
    (right : u a = v b)
    (extension : u y = t y → u a = t a)
    (falseProbe : v b ≠ t a) : False :=
  falseProbe (right.symm.trans (extension (left.symm.trans extra)))

-- A bridge to a third corner excludes an anchor on a beta role.
theorem separate (u w : X → Q) (c d h : X)
    (coarsen : u c = u d) (carry : w h = u d)
    (guard : w h ≠ u c) : False :=
  guard (carry.trans coarsen.symm)

-- Within a saturated alpha fibre, a matching column exists and cannot
-- equal the colliding column.
theorem other {I : Type} (row : I → X → Q) (i : I) (c d h : X)
    (sat : ∃ j, row j d = row i h) (eq : row i c = row i d)
    (diff : row i c ≠ row i h) :
    ∃ j, j ≠ i ∧ row j d = row i h := by
  obtain ⟨j,hj⟩ := sat
  refine ⟨j,?_,hj⟩
  intro r
  subst j
  exact diff (eq.trans hj)

-- The permutation of A relative to R is the permutation of X relative to B.
theorem same {I : Type} (r s b x : I → Q) (beta : Q → Q)
    (fromR : ∀ i, beta (r i) = b i) (fromS : ∀ i, beta (s i) = x i)
    (i j : I) (a : s i = r j) : x i = b j := by
  rw [← fromS,a,fromR]

-- Projection from an arbitrarily oriented edge lifts to the selected component.
theorem chosen {I : Type} (m n : I → X → Q) (above : X → X → Prop) (i : I)
    (avoid : ∀ a b c d, m i a = n i b → m i c = n i d → ¬ above b c)
    (a b c d : I → X)
    (h : ∀ j, m j (a j) = n j (b j))
    (k : ∀ j, m j (c j) = n j (d j)) : ¬ (∀ j, above (b j) (c j)) := by
  intro l
  exact avoid _ _ _ _ (h i) (k i) (l i)

#print axioms three
#print axioms four
#print axioms separate
#print axioms other
#print axioms same
#print axioms chosen
end Corner
