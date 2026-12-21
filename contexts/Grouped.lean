import Std

namespace Grouped
variable {E Q I : Type}

-- Labels here include their layer. Each single replacement is brought to
-- the front by permitted swaps, then evaluated by the same marker and suffix.
theorem all_slots (sing : E → Q) (eval : List E → Q) (pairs : List (E × E))
    (eq : ∀ p ∈ pairs, sing p.1 = sing p.2)
    (wire : ∀ l p r, pairs = l ++ p :: r → ∃ f : Q → Q,
      eval (l.map Prod.snd ++ p.1 :: r.map Prod.fst) = f (sing p.1) ∧
      eval (l.map Prod.snd ++ p.2 :: r.map Prod.fst) = f (sing p.2)) :
    eval (pairs.map Prod.fst) = eval (pairs.map Prod.snd) := by
  have go (r l : List (E × E)) (decomp : pairs = l ++ r) :
      eval (l.map Prod.snd ++ r.map Prod.fst) = eval (pairs.map Prod.snd) := by
    induction r generalizing l with
    | nil => simp [decomp]
    | cons p r ih =>
      obtain ⟨f,u,v⟩ := wire l p r decomp
      have h := eq p (by simp [decomp])
      rw [List.map_cons,u,h,← v]
      simpa using ih (l ++ [p]) (by simpa using decomp)
  simpa using go pairs [] rfl

-- The labels not chosen as representatives must include a missing output.
theorem distinguish (s : I → Q) (labels reps outside right : List I)
    (span : labels ⊆ reps ++ outside) (targets : right ⊆ reps)
    (witness : List Q) (many : reps.length < witness.length)
    (nd : witness.Nodup) (hit : witness ⊆ labels.map s) :
    ∃ a, a ∈ outside.map s ∧ a ∉ right.map s := by
  apply Classical.byContradiction
  intro h
  have sub : witness ⊆ reps.map s := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hit ha)
    rcases List.mem_append.mp (span hi) with hr | ho
    · exact List.mem_map.mpr ⟨i,hr,rfl⟩
    have mem : s i ∈ right.map s := by
      apply Classical.byContradiction
      exact fun b => h ⟨_,List.mem_map.mpr ⟨i,ho,rfl⟩,b⟩
    obtain ⟨j,hj,e⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨j,targets hj,e⟩
  have a := nd.length_le_of_subset sub
  rw [List.length_map] at a
  omega

-- For a diagonal family one block alone suffices, independent of test size.
theorem small_block (k : Nat) (sizes : List Nat)
    (few : sizes.sum < sizes.length*k) : ∃ z ∈ sizes, z < k := by
  induction sizes with
  | nil => simp at few
  | cons z t ih =>
    by_cases h : z < k
    · exact ⟨z,List.mem_cons_self,h⟩
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at few
    obtain ⟨x,hx,a⟩ := ih (by omega)
    exact ⟨x,List.mem_cons_of_mem _ hx,a⟩

-- A finite list of bad patterns, each charged only up to its own multiplicity.
theorem capacity (keys : List I) (bad : I → List Nat) (n : Nat)
    (many : (keys.map (fun i => (bad i).length)).sum < n) :
    ∃ t, t < n ∧ ∀ i ∈ keys, t ∉ bad i := by
  apply Classical.byContradiction
  intro h
  have sub : List.range n ⊆ keys.flatMap bad := by
    intro t ht
    apply Classical.byContradiction
    intro none
    exact h ⟨t,List.mem_range.mp ht, fun i hi a => none (List.mem_flatMap.mpr ⟨i,hi,a⟩)⟩
  have a := List.nodup_range.length_le_of_subset sub
  rw [List.length_range,List.length_flatMap] at a
  omega

#print axioms all_slots
#print axioms distinguish
#print axioms small_block
#print axioms capacity
end Grouped
