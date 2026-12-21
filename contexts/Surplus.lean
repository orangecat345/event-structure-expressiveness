import Std

namespace Surplus
variable {Q : Type}

def skip (i j : Nat) := if j < i then j else j+1

theorem row_bound (m : Nat)
    (codes blocked S : List Q) (tag : Q → Nat) (f : Nat → Q → Q)
    (nd : blocked.Nodup) (sub : blocked ⊆ codes)
    (sd : S.Nodup)
    (reach : ∀ x ∈ S, ∀ i < m, f i x ∈ codes)
    (avoid : ∀ x ∈ S, ∀ i < m, i ≠ tag x → f i x ∉ blocked)
    (inj : ∀ x ∈ S, ∀ y ∈ S, ∀ i < m, ∀ j < m,
      f i x = f j y → i=j ∧ x=y) :
    blocked.length + (m-1)*S.length ≤ codes.length := by
  let row (x : Q) := (List.range (m-1)).map (fun j => f (skip (tag x) j) x)
  have mem (x a : Q) (ha : a ∈ row x) :
      ∃ j < m-1, f (skip (tag x) j) x = a := by
    obtain ⟨j,hj,h⟩ := List.mem_map.mp ha
    exact ⟨j,List.mem_range.mp hj,h⟩
  have lt : ∀ i j, j < m-1 → skip i j < m := by
    intro i j h
    unfold skip
    split <;> omega
  have images : (S.flatMap row).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x hx
      apply List.pairwise_map.mpr
      apply List.pairwise_lt_range.imp_of_mem
      intro i j hi hj ij eq
      have same := (inj x hx x hx _ (lt _ _ (List.mem_range.mp hi))
        _ (lt _ _ (List.mem_range.mp hj)) eq).1
      unfold skip at same
      split at same <;> split at same <;> omega
    · apply List.Pairwise.imp_of_mem _ sd
      intro x y hx hy diff a ha b hb eq
      obtain ⟨i,hi,rfl⟩ := mem _ _ ha
      obtain ⟨j,hj,rfl⟩ := mem _ _ hb
      exact diff (inj x hx y hy _ (lt _ _ hi) _ (lt _ _ hj) eq).2
  have both : (blocked ++ S.flatMap row).Nodup := by
    refine List.nodup_append.mpr ⟨nd,images,?_⟩
    rintro a ha b hb rfl
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,hj,rfl⟩ := mem _ _ h
    exact avoid _ hx _ (lt _ _ hj) (by unfold skip; split <;> omega) ha
  have cap := both.length_le_of_subset (l₂:=codes) (by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact sub h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := mem _ _ h
    exact reach _ hx _ (lt _ _ hj))
  have count (l : List Q) : (l.flatMap row).length = (m-1)*l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_add]
      simp [row,Nat.add_comm]
  simpa [count] using cap

theorem retained_bound (m d k e : Nat) (pos : 0 < m)
    (codes blocked S : List Q) (tag : Q → Nat) (f : Nat → Q → Q)
    (total : codes.length = m*k+e)
    (bd : blocked.length = d*k) (nd : blocked.Nodup) (sub : blocked ⊆ codes)
    (survive : k ≤ S.length + e) (sd : S.Nodup)
    (reach : ∀ x ∈ S, ∀ i < m, f i x ∈ codes)
    (avoid : ∀ x ∈ S, ∀ i < m, i ≠ tag x → f i x ∉ blocked)
    (inj : ∀ x ∈ S, ∀ y ∈ S, ∀ i < m, ∀ j < m,
      f i x = f j y → i=j ∧ x=y) :
    (d-1)*k ≤ m*e := by
  have cap := row_bound m codes blocked S tag f nd sub sd reach avoid inj
  rw [bd,total] at cap
  have h := Nat.mul_le_mul_left (m-1) survive
  rw [Nat.mul_add,Nat.sub_mul m 1 k,Nat.sub_mul m 1 e, Nat.one_mul, Nat.one_mul] at h
  have h₁ : k ≤ m*k := by simpa using Nat.mul_le_mul_right k pos
  have h₂ : e ≤ m*e := by simpa using Nat.mul_le_mul_right e pos
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem prime_bound (m l k e x : Nat) (large : 2 ≤ m) (spare : x ≤ e)
    (codes blocked S : List Q) (tag : Q → Nat) (f : Nat → Q → Q)
    (total : codes.length = (m+l)*k+e)
    (bd : blocked.length = m*k+x) (nd : blocked.Nodup) (sub : blocked ⊆ codes)
    (survive : k ≤ S.length + x) (sd : S.Nodup)
    (reach : ∀ x ∈ S, ∀ i < m, f i x ∈ codes)
    (avoid : ∀ x ∈ S, ∀ i < m, i ≠ tag x → f i x ∉ blocked)
    (inj : ∀ x ∈ S, ∀ y ∈ S, ∀ i < m, ∀ j < m,
      f i x = f j y → i=j ∧ x=y) :
    (m-1-l)*k ≤ (m-1)*e := by
  have cap := row_bound m codes blocked S tag f nd sub sd reach avoid inj
  rw [bd,total] at cap
  have h := Nat.mul_le_mul_left (m-1) survive
  have ex := Nat.mul_le_mul_left (m-2) spare
  have sx : m-1 = (m-2)+1 := by omega
  rw [Nat.mul_add] at h
  have hx : (m-1)*x = (m-2)*x + x := by rw [sx,Nat.add_mul,Nat.one_mul]
  have he : (m-1)*e = (m-2)*e + e := by rw [sx,Nat.add_mul,Nat.one_mul]
  rw [Nat.add_mul] at cap
  rw [Nat.sub_mul (m-1) l k]
  omega

theorem odd_four (k u a b c d : Nat) (odd : k = 2*u+1)
    (ab : k ≤ a+b) (ac : k ≤ a+c) (ad : k ≤ a+d)
    (bc : k ≤ b+c) (bd : k ≤ b+d) (cd : k ≤ c+d) :
    2*k < a+b+c+d := by omega

#print axioms retained_bound
#print axioms prime_bound
#print axioms odd_four
end Surplus
