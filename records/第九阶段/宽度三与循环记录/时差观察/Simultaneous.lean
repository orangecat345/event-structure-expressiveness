import Std
/-!
Multiplication even when an entire block shares a single receiver context.
A separating context for a pair of letters may depend on that pair.
A letter's time of first change, however, is context independent.
-/
namespace SameContext

theorem leastNat {p : Nat → Prop} (a : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  classical
  obtain ⟨i,h⟩ := a
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : ∃ j, j < i ∧ p j
    · obtain ⟨j,e,m⟩ := small
      exact ih j e m
    · refine ⟨i,h,?_⟩
      intro j m
      apply Classical.byContradiction; intro no
      exact small ⟨j, by omega, m⟩

variable {I A C V Y M : Type}
theorem firstDifference {u v : I → A} (time : A → Nat) (diff : u ≠ v) :
    ∃ i, u i ≠ v i ∧ ∀ j, u j ≠ v j →
      min (time (u i)) (time (v i)) ≤ min (time (u j)) (time (v j)) := by
  classical
  let p := fun t => ∃ i, u i ≠ v i ∧ min (time (u i)) (time (v i)) = t
  have ex : ∃ t, p t := by
    apply Classical.byContradiction; intro no
    apply diff
    funext j
    apply Classical.byContradiction; intro d
    exact no ⟨_,j,d,rfl⟩
  obtain ⟨t,⟨i,g,rfl⟩,lo⟩ := leastNat ex
  exact ⟨i,g,fun j d => lo _ ⟨j,d,rfl⟩⟩

def Hides (time : A → Nat) (due : C → Nat) (s : C → A → V) : Prop :=
  ∀ c a b, due c < time a → due c < time b → s c a = s c b

def Challenges (time : A → Nat) (due : C → Nat) (y : C → A → Y) : Prop :=
  ∀ a b, a ≠ b → ∃ c, due c < time a ∧ due c < time b ∧ y c a ≠ y c b

def Valid (s : C → A → V) (y : C → A → Y) (f : (I → A) → M) : Prop :=
  ∀ c u v, f u = f v → (∀ i, s c (u i) = s c (v i)) → ∀ i, y c (u i) = y c (v i)

theorem forces_distinct {time : A → Nat} {due : C → Nat} {s : C → A → V} {y : C → A → Y}
    (hide : Hides time due s) (challenge : Challenges time due y)
    {f : (I → A) → M} (ok : Valid s y f) : Function.Injective f := by
  classical
  intro u v eq
  apply Classical.byContradiction; intro diff
  obtain ⟨i,ne,lt⟩ := firstDifference time diff
  obtain ⟨c,hu,hv,dis⟩ := challenge _ _ ne
  apply dis
  apply ok c u v eq _ i
  intro j
  by_cases same : u j = v j
  · rw [same]
  · have b := lt j same
    exact hide _ _ _ (by omega) (by omega)

def front {n : Nat} (a : A) (v : Fin n → A) : Fin (n+1) → A :=
  Fin.cases (motive := fun _ => A) a v

def words (m : Nat) : (n : Nat) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange m).flatMap fun a => (words m n).map (front a)

theorem countWords (m n : Nat) : (words m n).length = m^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.length_flatMap]
    simp only [List.length_map,ih]
    change ((List.finRange m).map (Function.const (Fin m) (m^n))).sum = _
    rw [List.map_const,List.length_finRange,List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

theorem allWords {m n : Nat} (x : Fin n → Fin m) : x ∈ words m n := by
  induction n with
  | zero =>
    rw [words,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [words]
    refine List.mem_flatMap.mpr ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => x i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [front]

theorem injectiveMap {f : A → M} (h : Function.Injective f) {l : List A}
    (nd : l.Nodup) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne e => ne (h e)) nd

theorem differentWords (m n : Nat) : (words m n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply injectiveMap _ ih
      intro u v e
      funext i
      simpa [front] using congrFun e i.succ
    · apply List.Pairwise.imp _ (List.nodup_finRange m)
      intro a b ne u hu v hv e
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
      exact ne (by simpa [front] using congrFun e 0)

theorem commonContextLower {m n k : Nat}
    {time : Fin m → Nat} {due : C → Nat} {s : C → Fin m → V} {y : C → Fin m → Y}
    (hide : Hides time due s) (challenge : Challenges time due y)
    {f : (Fin n → Fin m) → Fin k} (ok : Valid s y f) : m^n ≤ k := by
  have inj := forces_distinct hide challenge ok
  have nd := injectiveMap inj (differentWords m n)
  have sub : (words m n).map f ⊆ List.finRange k := fun _ _ => List.mem_finRange _
  simpa only [List.length_map,countWords,List.length_finRange] using nd.length_le_of_subset sub

theorem enumerateWords (m n : Nat) :
    ∃ enc : (Fin n → Fin m) → Fin (m^n), Function.Injective enc := by
  classical
  let l := words m n
  have len : l.length = m^n := countWords _ _
  have small : ∀ x, l.idxOf x < l.length := fun x => List.idxOf_lt_length_iff.mpr (allWords x)
  let enc : (Fin n → Fin m) → Fin (m^n) := fun x => ⟨l.idxOf x, by rw [← len]; exact small x⟩
  refine ⟨enc,?_⟩
  intro a b e
  have h : l.idxOf a = l.idxOf b := congrArg Fin.val e
  have get : ∀ x, l[l.idxOf x]? = some x := by
    intro x
    rw [List.getElem?_eq_getElem (small x),List.getElem_idxOf]
  exact Option.some.inj ((get a).symm.trans ((congrArg (fun i : Nat => l[i]?) h).trans (get b)))

theorem useIndividually {m : Nat} (n : Nat) {s : C → A → V} {y : C → A → Y}
    (g : A → Fin m) (enough : ∀ c a b, g a = g b → s c a = s c b → y c a = y c b) :
    ∃ f : (Fin n → A) → Fin (m^n), Valid s y f := by
  obtain ⟨enc,inj⟩ := enumerateWords m n
  refine ⟨fun x => enc (fun i => g (x i)),?_⟩
  intro c u v eq same i
  exact enough _ _ _ (congrFun (inj eq) i) (same i)

#print axioms firstDifference
#print axioms forces_distinct
#print axioms countWords
#print axioms allWords
#print axioms differentWords
#print axioms commonContextLower
#print axioms enumerateWords
#print axioms useIndividually
end SameContext
