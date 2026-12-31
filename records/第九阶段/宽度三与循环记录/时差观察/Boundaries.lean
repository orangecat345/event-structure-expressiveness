import Simultaneous
/-!
One stable option (index zero), then positive times in increasing order.
For a context c the observed symbol is the index, if positive and at most
clock c, and zero if the change is still hidden. Labels have no returns;
the caller renames successive runs 0,1,2,... within each context.
-/
namespace BoundaryBudget
open SameContext

structure Grid (C : Type) where
  last : Nat
  cuts : Nat
  clock : C → Nat
  value : C → Nat → Nat
  edge : Nat → Nat
  cap : ∀ c, clock c ≤ last
  up : ∀ c a b, a ≤ b → b ≤ last → value c a ≤ value c b
  left : edge 0 = 0
  right : edge (cuts+1) = last+1
  inc : ∀ i j, i < j → j ≤ cuts+1 → edge i < edge j
  /- The first cut is the least hidden discrepancy against zero. -/
  first : ∀ c j, clock c < j → j ≤ last → value c 0 ≠ value c j →
    1 ≤ cuts ∧ edge 1 ≤ j
  start : 0 < cuts → ∃ c, clock c < edge 1 ∧ value c 0 < value c (edge 1)
  /- Every later hidden change has a cut, and every further cut has a witness. -/
  allChanges : ∀ c j, clock c < j → j < last → value c j ≠ value c (j+1) →
    ∃ i, 0 < i ∧ i ≤ cuts ∧ edge i = j+1
  witness : ∀ i, 0 < i → i < cuts → ∃ c, clock c < edge (i+1)-1 ∧
    value c (edge (i+1)-1) < value c (edge (i+1))

variable {C : Type} (g : Grid C)
abbrev Letter := Fin (g.last+1)
abbrev Token := Fin (g.cuts+1)

def visible (c : C) (a : Letter g) : Nat :=
  if a.val ≤ g.clock c then a.val else 0
def want (c : C) (a : Letter g) := g.value c a.val

theorem bracket (a : Letter g) :
    ∃ i : Token g, g.edge i.val ≤ a.val ∧ a.val < g.edge (i.val+1) := by
  have feasible : ∃ j, a.val < g.edge j := ⟨g.cuts+1,by rw [g.right]; exact a.isLt⟩
  obtain ⟨j,hi,lo⟩ := leastNat feasible
  have le := lo (g.cuts+1) (by rw [g.right]; exact a.isLt)
  cases j with
  | zero => rw [g.left] at hi; omega
  | succ j =>
    have bot : g.edge j ≤ a.val := by
      by_cases h : a.val < g.edge j
      · have := lo _ h
        omega
      · omega
    exact ⟨⟨j,by omega⟩,bot,hi⟩

noncomputable def send (a : Letter g) : Token g := (bracket g a).choose

theorem no_between {a b : Letter g} (same : send g a = send g b)
    (r : Nat) (le : r ≤ g.cuts) (l : a.val < g.edge r) (h : g.edge r ≤ b.val) :
    False := by
  have u : g.edge (send g a).val ≤ a.val := (bracket g a).choose_spec.1
  have v : b.val < g.edge ((send g b).val+1) := (bracket g b).choose_spec.2
  rw [← same] at v
  have bounds := (send g a).isLt
  rcases Nat.lt_trichotomy r (send g a).val with e|e|e
  · have := g.inc _ _ e (by omega)
    omega
  · rw [e] at l
    omega
  · by_cases t : (send g a).val+1 < r
    · have := g.inc _ _ t (by omega)
      omega
    · have eq : r = (send g a).val+1 := by omega
      rw [eq] at h
      omega

theorem sufficient_lt {a b : Letter g} (c : C) (lt : a.val < b.val)
    (same : send g a = send g b) (view : visible g c a = visible g c b) :
    want g c a = want g c b := by
  have top : b.val ≤ g.last := by have := b.isLt; omega
  have later : g.clock c < b.val := by
    unfold visible at view
    split at view <;> split at view <;> omega
  unfold want
  by_cases zero : a.val = 0
  · rw [zero]
    apply Classical.byContradiction
    intro ne
    obtain ⟨le,ub⟩ := g.first c b.val later top ne
    exact no_between g same 1 le (by rw [zero,← g.left]; exact g.inc 0 1 (by omega) (by omega)) ub
  have early : g.clock c < a.val := by
    unfold visible at view
    split at view <;> split at view <;> omega
  have segment : ∀ n, a.val ≤ n → n ≤ b.val → g.value c a.val = g.value c n := by
    intro n left right
    induction left with
    | refl => rfl
    | @step t prev ih =>
      apply Eq.trans (ih (by omega))
      apply Classical.byContradiction
      intro ne
      change a.val ≤ t at prev
      obtain ⟨i,_,le,e⟩ := g.allChanges c t (by omega) (by omega) ne
      exact no_between g same i le (by omega) (by omega)
  exact segment b.val (by omega) (by omega)

theorem sufficient (c : C) (a b : Letter g)
    (same : send g a = send g b) (view : visible g c a = visible g c b) :
    want g c a = want g c b := by
  rcases Nat.lt_trichotomy a.val b.val with h|h|h
  · exact sufficient_lt g c h same view
  · exact congrArg _ (Fin.ext h)
  · exact (sufficient_lt g c h same.symm view.symm).symm

def pivot (i : Token g) : Letter g :=
  if i.val = 0 then ⟨0,by omega⟩ else
  ⟨g.edge (i.val+1)-1, by
    have t := i.isLt
    by_cases h : i.val+1 < g.cuts+1
    · have x := g.inc _ _ h (by omega)
      rw [g.right] at x
      omega
    · have x : i.val+1 = g.cuts+1 := by omega
      rw [x,g.right]
      omega⟩

def eventTime (i : Token g) : Nat :=
  if (pivot g i).val = 0 then g.last+1 else (pivot g i).val
def answer (c : C) (i : Token g) := want g c (pivot g i)
def obs (c : C) (i : Token g) := visible g c (pivot g i)

theorem hidden : Hides (eventTime g) g.clock (obs g) := by
  have alone : ∀ c i, g.clock c < eventTime g i → obs g c i = 0 := by
    intro c i t
    unfold eventTime at t
    unfold obs visible
    split at t <;> split <;> omega
  intro c a b h k
  rw [alone c a h,alone c b k]

theorem earlier {i j : Token g} (lt : i.val < j.val) :
    ∃ c, g.clock c < eventTime g i ∧ g.clock c < eventTime g j ∧ answer g c i ≠ answer g c j := by
  have u := j.isLt
  have step := g.inc (i.val+1) (j.val+1) (by omega) (by omega)
  have right : g.edge (i.val+1) ≤ (pivot g j).val := by
    unfold pivot
    split <;> simp only <;> omega
  have order : ∀ c, g.value c (g.edge (i.val+1)) ≤ g.value c (pivot g j).val :=
    fun c => g.up c _ _ right (by have := (pivot g j).isLt; omega)
  by_cases z : i.val = 0
  · obtain ⟨c,t,r⟩ := g.start (by omega)
    have p : (pivot g i).val = 0 := by simp [pivot,z]
    simp only [z,Nat.zero_add] at right order
    have e := order c
    have cap := g.cap c
    refine ⟨c,?_,?_,?_⟩
    · simp [eventTime,p]; omega
    · unfold eventTime; split <;> omega
    · unfold answer want; rw [p]; omega
  · obtain ⟨c,t,r⟩ := g.witness i.val (by omega) (by omega)
    have p : (pivot g i).val = g.edge (i.val+1)-1 := by simp [pivot,z]
    have e := order c
    have cap := g.cap c
    refine ⟨c,?_,?_,?_⟩
    · unfold eventTime; split <;> omega
    · unfold eventTime; split <;> omega
    · unfold answer want; rw [p]; omega

theorem incompatible : Challenges (eventTime g) g.clock (answer g) := by
  intro a b ne
  rcases Nat.lt_trichotomy a.val b.val with h|h|h
  · exact earlier g h
  · exact False.elim (ne (Fin.ext h))
  · obtain ⟨c,u,v,p⟩ := earlier g h
    exact ⟨c,v,u,Ne.symm p⟩

theorem minimal {n k : Nat} (f : (Fin n → Letter g) → Fin k)
    (ok : Valid (visible g) (want g) f) : (g.cuts+1)^n ≤ k := by
  let encode (x : Fin n → Token g) := f (fun i => pivot g (x i))
  have good : Valid (obs g) (answer g) encode := by
    intro c u v e same
    exact ok c (fun i => pivot g (u i)) (fun i => pivot g (v i)) e same
  exact commonContextLower (hidden g) (incompatible g) good

theorem achieved (n : Nat) :
    ∃ f : (Fin n → Letter g) → Fin ((g.cuts+1)^n), Valid (visible g) (want g) f :=
  useIndividually n (send g) (sufficient g)

#print axioms bracket
#print axioms sufficient
#print axioms hidden
#print axioms incompatible
#print axioms minimal
#print axioms achieved
end BoundaryBudget
