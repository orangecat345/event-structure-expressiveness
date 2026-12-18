import Std

namespace Profile
variable {K : Type} [DecidableEq K]

-- false indexes the P column, true the Q column.
def val (D : List K) (a b : K → K) (s : K × Bool) : K :=
  if s.2 then (if b s.1 ∈ D then b (a s.1) else b s.1) else a s.1

def Twice (D U : List K) (a b : K → K) (f : K) : Prop :=
  ∃ i j : K × Bool, i.1 ∈ U ∧ j.1 ∈ U ∧ i ≠ j ∧
    val D a b i = f ∧ val D a b j = f

-- sep is the symmetric backward closure of the guard conflicts.
def Strong (E D : List K) (sep : K → K → Prop) (x : K) : Prop :=
  (∀ e ∈ E, sep x e) ∧ (∀ d ∈ D, sep x d)

theorem alternative (E D U : List K) (a b : K → K) (sep : K → K → Prop)
    (symm : ∀ i j, sep i j → sep j i)
    (irr : ∀ i, ¬ sep i i)
    (hd : ∀ i ∈ D, ∀ d ∈ D, sep (a i) d)
    (hb : ∀ i ∈ D, ∀ e ∈ E, sep (a i) (b e))
    (x : K)
    (backA : ∀ v, v = x ∨ v = b x → ∀ d ∈ D, sep (a v) (a d) → sep v d)
    (backB : ∀ e ∈ E, sep (b (a x)) (b e) → sep (a x) e)
    (xc : ∀ e ∈ E, sep x e)
    (zc : ∀ e ∈ E, sep (b x) e)
    (hx : x ∈ D ∨ x ∈ U) (hz : b x ∈ D ∨ b x ∈ U)
    (ht : a x ∈ E ∨ a x ∈ D ∨ a x ∈ U)
    (comm : a (b x) = b (a x)) :
    Strong E D sep x ∨ Strong E D sep (b x) ∨ Strong E D sep (a x) ∨
      Twice D U a b (a (b x)) := by
  have xStrong (td : a x ∈ D) : Strong E D sep x :=
    ⟨xc, fun d dh => backA x (.inl rfl) d dh (symm _ _ (hd d dh _ td))⟩
  have zStrong (te : a x ∈ E) : Strong E D sep (b x) := by
    refine ⟨zc, fun d dh => backA _ (.inr rfl) d dh ?_⟩
    rw [comm]
    exact symm _ _ (hb d dh _ te)
  rcases ht with te|td|tu
  · exact .inr (.inl (zStrong te))
  · exact .inl (xStrong td)
  rcases hz with zd|zu
  · have fn : b (a x) ∉ D := by
      rw [← comm]
      exact fun h => irr _ (hd _ zd _ h)
    rcases hx with xd|xu
    · right; right; left
      refine ⟨fun e eh => backB e eh ?_,hd _ xd⟩
      rw [← comm]
      exact hb _ zd e eh
    · right; right; right
      refine ⟨(x,true),(a x,true),xu,tu,?_,?_,?_⟩
      · intro h
        have eq : x = a x := congrArg Prod.fst h
        exact fn (eq ▸ zd : b (a x) ∈ D)
      · simp [val,zd,comm]
      · simp [val,fn,comm]
  · by_cases fd : b (a x) ∈ D
    · right; left
      refine ⟨zc,fun d dh => backA _ (.inr rfl) d dh ?_⟩
      rw [comm]
      exact symm _ _ (hd d dh _ fd)
    · right; right; right
      exact ⟨(b x,false),(a x,true),zu,tu,by simp,by simp [val],by simp [val,fd,comm]⟩

-- Counting surplus occurrences of distinct endpoints in a list of table cells.
theorem slots (cells F weak : List K) (nd : F.Nodup) (nw : weak.Nodup)
    (sub : weak ⊆ F) (cover : ∀ x ∈ F, 1 ≤ cells.count x)
    (double : ∀ x ∈ weak, 2 ≤ cells.count x) :
    F.length + weak.length ≤ cells.length := by
  induction F generalizing cells weak with
  | nil =>
    have h : weak = [] := by simpa using sub
    simp [h]
  | cons x xs ih =>
    obtain ⟨hx,nt⟩ := List.nodup_cons.mp nd
    have mem : x ∈ cells := List.count_pos_iff.mp (cover x (by simp))
    have rest : weak.erase x ⊆ xs := by
      intro z hz
      have ne : z ≠ x := by
        intro eq
        subst z
        exact (List.Nodup.not_mem_erase nw) hz
      exact (List.mem_cons.mp (sub (List.mem_of_mem_erase hz))).resolve_left ne
    have once : ∀ z ∈ xs, 1 ≤ (cells.erase x).count z := by
      intro z hz
      have ne : z ≠ x := by rintro rfl; contradiction
      rw [List.count_erase_of_ne ne]
      exact cover z (by simp [hz])
    have twice : ∀ z ∈ weak.erase x, 2 ≤ (cells.erase x).count z := by
      intro z hz
      have ne : z ≠ x := by rintro rfl; exact hx (rest hz)
      rw [List.count_erase_of_ne ne]
      exact double z (List.mem_of_mem_erase hz)
    have n := nw.erase x
    rw [List.length_cons]
    by_cases w : x ∈ weak
    · have m : x ∈ cells.erase x := by
        apply List.count_pos_iff.mp
        rw [List.count_erase_self]
        have := double x w
        omega
      have bound := ih ((cells.erase x).erase x) _ nt n rest (by
        intro z hz
        rw [List.count_erase_of_ne (show z ≠ x by rintro rfl; contradiction)]
        exact once z hz) (by
        intro z hz
        rw [List.count_erase_of_ne (show z ≠ x by rintro rfl; exact hx (rest hz))]
        exact twice z hz)
      rw [List.length_erase_of_mem m,List.length_erase_of_mem mem,
          List.length_erase_of_mem w] at bound
      have := double x w
      have := List.count_le_length (a := x) (l := cells)
      omega
    · have bound := ih (cells.erase x) _ nt n rest once twice
      rw [List.erase_of_not_mem w,List.length_erase_of_mem mem] at bound
      have := List.length_pos_of_mem mem
      omega

theorem step (e d u f p q r total clique : Nat)
    (partition : total = e+d+u) (lift : p+q+r ≤ clique)
    (surplus : p+f ≤ r+2*u) :
    2*(e+p+d+q) + p+f ≤ 2*(total+clique) := by omega

-- The finite profile premises come from the two reduced two-copy checks.
theorem bound3 (e d u f p q r total clique : Nat)
    (partition : total = e+d+u) (lift : p+q+r ≤ clique)
    (surplus : p+f ≤ r+2*u)
    (faceE : 18 ≤ e+p) (faceD : 18 ≤ d+q) (minF : 9 ≤ f)
    (anchors : 4 ≤ p) (six : e ≤ 13 → 6 ≤ p) (five : e ≤ 14 → 5 ≤ p) :
    44 ≤ total + clique := by
  have := step e d u f p q r total clique partition lift surplus
  omega

theorem bound4 (e d u p : Nat) (profile : 44 ≤ e+p)
    (freeze : 27 ≤ d) (witness : p ≤ u) : 71 ≤ e+d+u := by omega

-- An abstract trajectory accepted by the relaxation, not a circuit.
-- Its potential grows at most 5/2, so these inequalities alone have a ceiling.
theorem ceiling (k p a : Nat) (pk : p ≤ k) (ak : a ≤ k) :
    let u := (k+p+1)/2
    p ≤ u ∧ a ≤ 2*u ∧ p+a ≤ 2*u ∧
    2*p ≤ 2*k+u ∧ 2*((2*k+u)+2*p+1) ≤ 5*(k+p+1) := by
  dsimp
  omega

#print axioms ceiling
#print axioms alternative
#print axioms slots
#print axioms step
#print axioms bound3
#print axioms bound4
end Profile
