import Std
namespace WM.Taps
open scoped Classical
variable {J : Type}

abbrev Rows (J : Type) := List (J → Bool)
def absent (s : List J) (x : J → Bool) := s.all (fun i => !x i)
def equal (k : Nat) (r t : Rows J) :=
  ∀ s : List J, s.length ≤ k → r.countP (absent s) = t.countP (absent s)

theorem sameSize {k : Nat} {r t : Rows J} (h : equal k r t) :
    r.length=t.length := by
  have g:=h [] (Nat.zero_le _)
  have all (w : Rows J) : w.countP (absent [])=w.length :=
    List.countP_eq_length.mpr (fun _ _=>rfl)
  rwa [all,all] at g

theorem branch (r : Rows J) (s : List J) (i : J) :
    (r.filter (fun x=> !x i)).countP (absent s) = r.countP (absent (i::s)) := by
  simp only [List.countP_eq_length_filter,List.filter_filter]
  have eq : (fun a:J → Bool => absent s a && !a i) = absent (i::s) := by
    funext a
    simp [absent,Bool.and_comm]
  rw [eq]

theorem complementary (r : Rows J) (s : List J) (i : J) :
    (r.filter (fun x=>x i)).countP (absent s) + r.countP (absent (i::s)) =
       r.countP (absent s) := by
  rw [←branch]
  simpa [List.countP_append] using
    (List.filter_append_perm (fun x : J → Bool=>x i) r).countP_eq (absent s)

theorem separate {k : Nat} {r t : Rows J} (h : equal (k+1) r t) (i : J) :
    equal k (r.filter (fun x=>x i)) (t.filter (fun x=>x i)) ∧
    equal k (r.filter (fun x=> !x i)) (t.filter (fun x=> !x i)) := by
  constructor
  · intro s le
    have u:=complementary r s i
    have v:=complementary t s i
    rw [h _ (by simp;omega),h _ (by omega)] at u
    omega
  · intro s le
    rw [branch,branch]
    exact h _ (by simp;omega)

theorem cancellation {k : Nat} {r t : Rows J} (h : equal k r t)
    {a : J → Bool} (ha : a ∈ r) (hb : a ∈ t) :
    equal k (r.erase a) (t.erase a) := by
  intro s n
  have g:=h s n
  rw [(List.perm_cons_erase ha).countP_eq,(List.perm_cons_erase hb).countP_eq,
      List.countP_cons,List.countP_cons] at g
  omega

/-- Agreement on all at most k simultaneous registration probes determines
    any multiset with fewer than 2^k hidden rows. Repetition is allowed. -/
theorem sparse (k : Nat) (r t : Rows J) (h : equal k r t) (small : r.length<2^k) :
    r.Perm t := by
  have size:=sameSize h
  by_cases common : ∃ x, x∈r ∧ x∈t
  · obtain ⟨x,a,b⟩:=common
    have l:=List.length_erase_of_mem a
    have nz:=List.length_pos_of_mem a
    have p:=sparse k _ _ (cancellation h a b) (by omega)
    exact (List.perm_cons_erase a).trans ((p.cons _).trans (List.perm_cons_erase b).symm)
  by_cases emp : r.length=0
  · have em : t.length=0:=by omega
    simp [List.length_eq_zero_iff.mp emp,List.length_eq_zero_iff.mp em]
  obtain ⟨x,a⟩:=List.length_pos_iff_exists_mem.mp (show 0<r.length by omega)
  obtain ⟨y,b⟩:=List.length_pos_iff_exists_mem.mp (show 0<t.length by omega)
  have diff : ∃ i, x i≠y i := by
    apply Classical.byContradiction
    intro all
    have eq : x=y := by
      funext i
      exact Classical.byContradiction (fun q=>all ⟨i,q⟩)
    exact common ⟨x,a,eq.symm ▸ b⟩
  obtain ⟨i,d⟩:=diff
  cases k with
  | zero => simp at small; simp [small] at emp
  | succ k =>
    have sub:=separate h i
    have lt:= (List.filter_append_perm (fun z : J→Bool => z i) r).length_eq
    rw [List.length_append] at lt
    rw [Nat.pow_succ] at small
    have both (p : (J → Bool) → Bool) (e : equal k (r.filter p) (t.filter p))
        (g : p x=true ∨ p y=true) : 2^k ≤ (r.filter p).length := by
      apply Nat.le_of_not_gt
      intro tiny
      have eq:=sparse k _ _ e tiny
      rcases g with g|g
      · have b':=eq.mem_iff.mp (List.mem_filter.mpr ⟨a,g⟩)
        exact common ⟨x,a,(List.mem_filter.mp b').1⟩
      · have a':=eq.mem_iff.mpr (List.mem_filter.mpr ⟨b,g⟩)
        exact common ⟨y,(List.mem_filter.mp a').1,b⟩
    have u:=both _ sub.1 (by grind)
    have v:=both _ sub.2 (by grind)
    omega
termination_by (k,r.length)
decreasing_by
  · have :=List.length_pos_of_mem a
    simp_wf
    omega
  · exact Prod.Lex.left _ _ (by omega)

end WM.Taps
#print axioms WM.Taps.branch
#print axioms WM.Taps.complementary
#print axioms WM.Taps.separate
#print axioms WM.Taps.sparse

