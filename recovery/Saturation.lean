import Std

/- Finite lemmas used in saturation.md. The passage from controllers to
   slices, and construction of the upper bounds, are separate arguments. -/
namespace Saturation

variable {C R : Type}

theorem full_coverage {targets slots : List C}
    (distinct : targets.Nodup) (covered : targets ⊆ slots)
    (budget : slots.length ≤ targets.length) : slots ⊆ targets := by
  intro x hx
  apply Classical.byContradiction
  intro bad
  have nd : (x :: targets).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
  have subset : x :: targets ⊆ slots := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hx
    · exact covered h
  have := nd.length_le_of_subset subset
  simp only [List.length_cons] at this
  omega

theorem shorten_duplicate {l : List C} (h : ¬ l.Nodup) :
    ∃ m : List C, l ⊆ m ∧ m.length < l.length := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a ∈ as
    · refine ⟨as, ?_, by simp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h' <;> assumption
    have n : ¬ as.Nodup := fun d => h (List.nodup_cons.mpr ⟨ha,d⟩)
    obtain ⟨m, sub, lt⟩ := ih n
    refine ⟨a :: m, ?_, by simpa⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · simp
    · exact List.mem_cons.mpr (.inr (sub h'))

theorem no_repeat {targets slots : List C}
    (distinct : targets.Nodup) (covered : targets ⊆ slots)
    (budget : slots.length ≤ targets.length) : slots.Nodup := by
  apply Classical.byContradiction
  intro h
  obtain ⟨m, sub, lt⟩ := shorten_duplicate h
  have bound := distinct.length_le_of_subset (List.Subset.trans covered sub)
  omega

-- No point outside the d slice can be decoded from any of its full rows.
theorem closed_d (P Q : C → C) (rows targets : List C)
    (d : C → Prop) (dt : ∀ t ∈ targets, d t) (nd : targets.Nodup)
    (cover : targets ⊆ rows.map P ++ rows.map Q)
    (budget : 2 * rows.length = targets.length) (x : C) (hx : x ∈ rows) :
    d (P x) ∧ d (Q x) := by
  have eq := full_coverage nd cover (by simp; omega)
  constructor
  · exact dt _ (eq (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hx,rfl⟩))))
  · exact dt _ (eq (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hx,rfl⟩))))

-- Q selects c or ca. Distinct Q outputs force a link to d.
theorem Q_link (D U : C → Prop) (a b Q : C → C) (x v u : C)
    (xcase : D x ∨ U x) (vcase : D v ∨ U v)
    (link : a x = v) (zx : D (b x)) (fv : ¬ D (b v))
    (q1 : U x → Q x = b v) (q2 : U v → Q v = b v)
    (sel1 : D v → u = x) (sel2 : U v → u = v)
    (inj : U x → U v → Q x = Q v → x = v) :
    D (a u) ∨ ∃ p, D p ∧ a p = u := by
  rcases vcase with t | t
  · exact .inl (by rw [sel1 t,link]; exact t)
  · rcases xcase with h | h
    · exact .inr ⟨x,h,link.trans (sel2 t).symm⟩
    · have eq := inj h t ((q1 h).trans (q2 t).symm)
      rw [eq] at zx
      exact False.elim (fv zx)

theorem transported (D : C → Prop) (a move : C → C) (u : C)
    (sep : ∀ x, D x → ¬ D (a x))
    (first : D (a u) → D (a (move u)))
    (next : ∀ p, D p → a p = u → D (move p) ∧ a (move p) = move u)
    (link : D (a u) ∨ ∃ p, D p ∧ a p = u) : ¬ D (move u) := by
  intro bad
  rcases link with h | ⟨p,h,t⟩
  · exact sep _ bad (first h)
  · obtain ⟨d,e⟩ := next p h t
    exact sep _ d (e.symm ▸ bad)

-- The two groups pass through the same matched table, then both move to d.
theorem matching_parity (l : List R) (P Q M DP DQ : R → Bool)
    (toP : ∀ r ∈ l, P r = M r) (toQ : ∀ r ∈ l, Q r = M r)
    (dP : ∀ r ∈ l, DP r = P r) (dQ : ∀ r ∈ l, DQ r = Q r) (j : Nat) :
    l.countP DP + l.countP DQ ≠ 2*j + 1 := by
  have h : l.countP DP = l.countP DQ := by
    apply List.countP_congr
    intro r hr
    rw [dP r hr, dQ r hr, toP r hr, toQ r hr]
  omega

-- h=5s and 2*cost(s)=h+1. The d slices have no slack.
theorem budget (j e d u : Nat)
    (ord : d ≤ e) (low : 5*(2*j+1) ≤ d) (reserve : 5*(2*j+1) ≤ 2*u)
    (bad : e + d + u ≤ 25*j+14) :
    d = 5*(2*j+1) ∧ e ≤ 5*(2*j+1)+1 ∧
    (e = 5*(2*j+1)+1 → u = 5*j+3) := by omega

theorem split_counts (j n x y : Nat) (roots : 4*j+2 ≤ n)
    (one : n + (4*j+2) + (2*j+1) ≤ 5*(2*j+1)+1)
    (two : n + (4*j+2) + x ≤ 5*(2*j+1)+1)
    (groups : 2*(j+1) ≤ x) (balance : y = n + (4*j+2) + (2*j+1)) :
    n = 4*j+2 ∧ x = 2*j+2 ∧ y = 5*(2*j+1) := by omega

theorem outside_counts (j n x y z : Nat) (roots : 4*j+2 ≤ n)
    (one : n + (4*j+2) + x ≤ 5*(2*j+1)+1)
    (two : n + (4*j+2) + y ≤ 5*(2*j+1)+1)
    (both : 2*j+2 ≤ x ∧ 2*j+2 ≤ y)
    (balance : x + (2*j+1) + z = 5*j+3) :
    n = 4*j+2 ∧ x = 2*j+2 ∧ y = 2*j+2 ∧ z = j := by omega

theorem last_count (j : Nat) (targets common : List C) (P Q : C → C)
    (nd : targets.Nodup) (need : targets.length = 2*j+1)
    (size : common.length = j)
    (cover : targets ⊆ common.map P ++ common.map Q) : False := by
  have b := nd.length_le_of_subset cover
  simp only [List.length_append,List.length_map] at b
  omega

#print axioms full_coverage
#print axioms no_repeat
#print axioms closed_d
#print axioms Q_link
#print axioms transported
#print axioms matching_parity
#print axioms budget
#print axioms split_counts
#print axioms outside_counts
#print axioms last_count
end Saturation
