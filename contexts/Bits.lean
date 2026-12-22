import Std
namespace Bits
variable {T B I C Q X : Type}

-- Each vertex gives all single-selection codes. A label consists of a
-- separating bit together with one local column on each side.
def bad (z : T → B → C → Q) (read : B → I → Bool)
    (t : T) (l : I × C × C) : Prop :=
  ∃ x y, read x l.1 = false ∧ read y l.1 = true ∧ z t x l.2.1 = z t y l.2.2

theorem find_bit (z : T → B → C → Q) (read : B → I → Bool)
    (inj : ∀ x y, (∀ i, read x i = read y i) → x=y)
    (t : T) (x y : B) (a b : C) (diff : x ≠ y) (eq : z t x a = z t y b) :
    ∃ l, bad z read t l := by
  apply Classical.byContradiction
  intro no
  apply diff
  apply inj
  intro i
  cases h : read x i <;> cases g : read y i
  · rfl
  · exact False.elim (no ⟨(i,a,b),x,y,h,g,eq⟩)
  · exact False.elim (no ⟨(i,b,a),y,x,g,h,eq.symm⟩)
  · rfl

theorem separated (z : T → B → C → Q) (read : B → I → Bool)
    (inj : ∀ x y, (∀ i, read x i = read y i) → x=y)
    (edge : T → T → I × C × C → Prop)
    (force : ∀ f : T → I × C × C, ∃ t s, edge t s (f t) ∧ f t = f s)
    (avoid : ∀ t s l, edge t s l → bad z read t l → bad z read s l → False) :
    ∃ t, ∀ x y a b, z t x a = z t y b → x=y := by
  apply Classical.byContradiction
  intro h
  have fail : ∀ t, ∃ l, bad z read t l := by
    intro t
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨t,?_⟩
    intro x y a b eq
    apply Classical.byContradiction
    exact fun ne => no (find_bit z read inj t x y a b ne eq)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice fail
  obtain ⟨t,s,e,a⟩ := force f
  exact avoid t s _ e (hf t) (by rw [a]; exact hf s)

-- The two pairs of blocks need not be the same at the two endpoints.
theorem forbidden (a b c e : Q) (addA addC addE : Q → Q)
    (u v w t : Q)
    (left : a=b) (right : c=e)
    (ae : addE a = u) (be : addE b = v)
    (ac : addC a = w) (bc : addC b = t)
    (ca : addA c = w) (ea : addA e = u)
    (probe : v ≠ t) : False := by
  exact probe (calc
    v = addE b := be.symm
    _ = u := by rw [← left,ae]
    _ = addA e := ea.symm
    _ = w := by rw [← right,ca]
    _ = addC a := ac.symm
    _ = t := by rw [left,bc])

-- Once a pair of gates is known, the first block identifies the local column.
-- An individual column is injective. Distinct columns need not be disjoint
-- within one block.
theorem recover (z : B → C → X → Q)
    (single : ∀ b c x y, z b c x = z b c y → x=y)
    (column : B → C) (b d : B) (x y : X)
    (same : (b,z b (column b) x) = (d,z d (column d) y)) : x=y := by
  obtain ⟨r,g⟩ := Prod.mk.inj same
  subst d
  exact single _ _ _ _ g

-- When b is present the shared probe should accept before the choice on
-- the larger vertex and with e, and refuse after c.
theorem priority (chosen : Option Bool) :
    (chosen.getD true = true) ↔ chosen ≠ some false := by
  cases chosen with
  | none => simp
  | some b => cases b <;> simp

#print axioms find_bit
#print axioms separated
#print axioms forbidden
#print axioms recover
#print axioms priority
end Bits
