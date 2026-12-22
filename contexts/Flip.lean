import Std
namespace Flip
variable {Q B : Type}

-- A terminal sample is injective already at every predecessor along a fixed suffix.
theorem lift {I : Type} (before after : I → Q) (f : Q → Q)
    (reach : ∀ i, after i = f (before i))
    (inj : ∀ i j, after i = after j → i = j) :
    ∀ i j, before i = before j → i = j := by
  intro i j h
  apply inj
  rw [reach,reach,h]

-- Compare the sizes of opposite fibres by one blind update.
theorem equal_sizes (X Y : List Q) (a : Q → Q)
    (nx : X.Nodup) (ny : Y.Nodup)
    (inj : ∀ x ∈ X, ∀ y ∈ X, a x = a y → x = y)
    (into : ∀ x ∈ X, a x ∈ Y) (onto : ∀ y ∈ Y, ∃ x ∈ X, a x = y) :
    X.length = Y.length := by
  have n : (X.map a).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nx
    intro x y hx hy h eq
    exact h (inj x hx y hy eq)
  have le := n.length_le_of_subset (l₂:=Y) (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact into x hx)
  have ge := ny.length_le_of_subset (l₂:=X.map a) (by
    intro y hy
    exact List.mem_map.mpr (onto y hy))
  rw [List.length_map] at le ge
  exact Nat.le_antisymm le ge

def flip (w : Nat → Bool) (i j : Nat) := if j = i then !(w j) else w j

-- Boolean-cube induction by flipping one differing position.
theorem flat (f : (Nat → Bool) → Nat) (n : Nat)
    (invariant : ∀ w i, i < n → f w = f (flip w i))
    (depends : ∀ x y, (∀ i, i < n → x i = y i) → f x = f y)
    (x y : Nat → Bool) : f x = f y := by
  suffices ∀ k ≤ n, ∃ z, f x = f z ∧ ∀ i, i < k → z i = y i by
    obtain ⟨z,h,g⟩ := this n (Nat.le_refl n)
    exact h.trans (depends z y g)
  intro k
  induction k with
  | zero => exact fun _ => ⟨x,rfl,fun _ hi => by omega⟩
  | succ k ih =>
    intro h
    obtain ⟨z,eq,g⟩ := ih (by omega)
    by_cases t : z k = y k
    · refine ⟨z,eq,?_⟩
      intro j hj
      by_cases he : j = k
      · exact he ▸ t
      exact g _ (by omega)
    · refine ⟨flip z k,eq.trans (invariant z k h),?_⟩
      intro j hj
      by_cases he : j = k
      · subst j
        simp [flip]
        cases a : z k <;> cases b : y k <;> simp_all
      simpa [flip,he] using g j (by omega)

theorem multiple (k n : Nat) (labels : List B) (count : B → Nat) (base : B)
    (same : ∀ x ∈ labels, count x = count base)
    (volume : k = (labels.map count).sum) (cube : labels.length = 2^n) : 2^n ∣ k := by
  have eq : ∀ l : List B, l ⊆ labels → (l.map count).sum = l.length * count base := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have sub : l ⊆ labels := fun _ ht => h (by simp [ht])
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [ih sub,same a (h (by simp)),Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [volume,eq labels (fun _ h => h),cube]
  exact Nat.dvd_mul_right _ _

-- Local truth table for the entropy argument. A fresh alternative witness
-- at all other toggled coordinates excludes a false positive prediction.
theorem missing (coded changed predicted : Bool)
    (steady : changed = false → predicted = coded)
    (toggle : changed = true → coded = true → predicted = false)
    (lost : predicted = true) : (coded != changed) = true := by
  cases coded <;> cases changed <;> simp_all

-- At a fixed test vector and root index, different chosen subsets have
-- different codes when all toggles have a readable witness.
theorem different {I : Type} (value : (I → Bool) → Q) (seen : I → Q → Bool)
    (read : ∀ j i, seen i (value j) = j i)
    {s t : I → Bool} (eq : value s = value t) : s = t := by
  funext i
  rw [← read s i, ← read t i, eq]

#print axioms lift
#print axioms equal_sizes
#print axioms flat
#print axioms multiple
#print axioms missing
#print axioms different
end Flip
