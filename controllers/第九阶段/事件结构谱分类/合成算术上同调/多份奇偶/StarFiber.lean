import Std
namespace Spectrum.History.Counter
namespace Spokes

variable {X Y Z R C : Type}

/-- Two crossing equalities sharing their first axis must use the same leaf
    on that axis. Put both source words at their common corner. -/
theorem meetCorner (f : X → Y → Z → C) (o a b : X) (y v : Y) (z w : Z)
    (ha : a ≠ o) (hb : b ≠ o)
    (apart : ∀ x x' y y' z z', x ≠ o → x' ≠ o → f x y z = f x' y' z' → x = x')
    (left : ∀ t, f o v t = f a y t) (right : ∀ t, f o t w = f b t z) :
    a = b := by
  exact apart a b y v w z ha hb ((left w).symm.trans (right v))

/-- A double centre cannot use a different leaf in a third coordinate's
    presence if a crossing is available there. -/
theorem doubleCorner (f : X → Y → Z → C) (o a b : X) (y v : Y) (z w : Z)
    (ha : a ≠ o) (hb : b ≠ o)
    (apart : ∀ x x' y y' z z', x ≠ o → x' ≠ o → f x y z = f x' y' z' → x = x')
    (diag : ∀ t, f o y t = f a v t) (cross : ∀ t, f o t w = f b t z) :
    a = b :=
  apart a b v y w z ha hb ((diag w).symm.trans (cross y))

/-- Two different swaps forbid any equality changing just the first of
    these two coordinates, even across two different exterior contexts. -/
theorem lockFirst (f : X → Y → R → C) (o a b : X) (u v w : Y)
    (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b)
    (apart : ∀ x x' y y' r t, x ≠ o → x' ≠ o → f x y r = f x' y' t → x = x')
    (cyl : ∀ x x' y r t, f x y r = f x' y t → ∀ z, f x z r = f x' z t)
    (ca : ∀ r, f o v r = f a u r) (cb : ∀ r, f o w r = f b u r)
    (x x' : X) (y : Y) (r t : R) (h : f x y r = f x' y t) : x = x' := by
  have deny : ∀ (l : X) (s t : R), l ≠ o → f o y s ≠ f l y t := by
    intro l s t hl eq
    have e := apart a l u v s t ha hl ((ca s).symm.trans (cyl _ _ _ _ _ eq v))
    have d := apart b l u w s t hb hl ((cb s).symm.trans (cyl _ _ _ _ _ eq w))
    exact hab (e.trans d.symm)
  by_cases hx : x = o
  · subst x
    by_cases hk : x' = o
    · exact hk.symm
    · exact (deny x' r t hk h).elim
  · by_cases hk : x' = o
    · subst x'
      exact (deny x t r hx h.symm).elim
    · exact apart x x' y y r t hx hk h

/-- If the Y coordinate is noncentral keep the entire row. For the remaining
    column keep all X symbols which are neither centre nor possible leaf. -/
theorem pairBank (f : X → Y → R → C) (u : Y) (rigid : X → Prop)
    (fixed : ∀ x x' y y' r t, rigid x → f x y r = f x' y' t → x = x')
    (apart : ∀ x x' y y' r t, y ≠ u → y' ≠ u → f x y r = f x' y' t → y = y')
    (lockedX : ∀ x x' y r t, f x y r = f x' y t → x = x')
    (lockedY : ∀ x y y' r t, f x y r = f x y' t → y = y')
    (x x' : X) (y y' : Y) (r t : R)
    (i : y ≠ u ∨ rigid x) (j : y' ≠ u ∨ rigid x')
    (h : f x y r = f x' y' t) : x = x' ∧ y = y' := by
  have split : x = x' ∨ y = y' := by
    rcases i with i | i
    · rcases j with j | j
      · exact Or.inr (apart _ _ _ _ _ _ i j h)
      · exact Or.inl (fixed _ _ _ _ _ _ j h.symm).symm
    · exact Or.inl (fixed _ _ _ _ _ _ i h)
  rcases split with e | e
  · subst x'
    exact ⟨rfl, lockedY _ _ _ _ _ h⟩
  · subst y'
    exact ⟨lockedX _ _ _ _ _ h,rfl⟩

/-- Independent banks of representatives multiply without assuming the
    remaining coordinate system is a product of local machines. -/
theorem tensorBank (f : X → R → C) (base : X)
    (free : ∀ x y r t, f x r = f y t → x = y)
    (cyl : ∀ x r t, f x r = f x t → f base r = f base t)
    (ext : ∀ r t, f base r = f base t → r = t)
    (p q : X × R) (h : f p.1 p.2 = f q.1 q.2) : p = q := by
  obtain ⟨x,r⟩ := p
  obtain ⟨y,t⟩ := q
  change f x r = f y t at h
  have e := free x y r t h
  subst y
  exact Prod.ext rfl (ext _ _ (cyl _ _ _ h))

/-- A nontrivial collision remains nontrivial under a common input. -/
theorem persistent (f : X → R → C) (a b u v : X) (r t : R)
    (cyl : ∀ x r t, f x r = f x t → ∀ z, f z r = f z t)
    (row : ∀ x y r, f x r = f y r → x = y)
    (neq : a ≠ b) (before : f a r = f b t) (after : f u r = f v t) : u ≠ v := by
  intro e
  subst v
  exact neq (row a b t ((cyl u r t after a).symm.trans before))

end Spokes
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Spokes.meetCorner
#print axioms Spectrum.History.Counter.Spokes.doubleCorner
#print axioms Spectrum.History.Counter.Spokes.lockFirst
#print axioms Spectrum.History.Counter.Spokes.pairBank
#print axioms Spectrum.History.Counter.Spokes.tensorBank
#print axioms Spectrum.History.Counter.Spokes.persistent
