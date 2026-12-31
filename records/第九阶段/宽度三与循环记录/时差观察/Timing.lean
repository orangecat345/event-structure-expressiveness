import DecisionTree
/-!
Critical monotone observations for a two-stage pulse receiver.
Arithmetic over integer ticks, not a model of analog edge behavior.
-/
namespace Timing
open Adaptive
open Adaptive.Tree

theorem positive (first rise width delay : Int) (w : 0 < width) :
    max (first + delay) rise < first + width + delay ↔
    rise - (first + width) < delay := by omega

theorem enough (first rise width delay start high : Int) (w : high ≤ width) :
    max (first + delay) (rise + start) + high ≤ first + width + delay ↔
    rise - (first + width) ≤ delay - start - high := by omega

theorem twoTests (first rise width delay start high low : Int)
    (w : high ≤ width) (p : 0 < low) :
    let gap := max 0 (rise - (first + width))
    (max (first + delay) (rise + start) + high ≤ first + width + delay ∧
      first + width + delay + low ≤ rise + delay) ↔
    low ≤ gap ∧ gap ≤ delay-start-high := by
  dsimp
  omega

theorem nextSurvives (u v M d : Int) (before : u ≤ v)
    (good : M - u ≤ d) : M - v ≤ d := by omega

theorem clipTail (outer inner stop left gamma : Int)
    (within : left ≤ outer) (short : inner - left < gamma) (bounded : stop ≤ inner) :
    stop - outer < gamma := by omega

/- One threshold separates two error intervals exactly in a half-open gap.
Units can be doubled to express half ticks. -/
theorem splits (lo hi t d : Int) (a : 0 ≤ d) :
    ((∀ x, lo - d ≤ x → x ≤ lo + d → x < t) ∧
     (∀ y, hi - d ≤ y → y ≤ hi + d → t ≤ y)) ↔ lo+d < t ∧ t ≤ hi-d := by
  constructor
  · intro h
    exact ⟨h.1 _ (by omega) (by omega),h.2 _ (by omega) (by omega)⟩
  · intro h
    constructor <;> intros <;> omega

theorem collision (lo hi d : Int) (ord : lo ≤ hi)
    (touch : hi-lo ≤ 2*d) :
    ∃ w, (lo-d ≤ w ∧ w ≤ lo+d) ∧ (hi-d ≤ w ∧ w ≤ hi+d) := by
  exact ⟨lo+d,by omega⟩

theorem disjoint (a b c d t : Int) (no : b ≤ c) :
    ¬ ((a < t ∧ t ≤ b) ∧ (c < t ∧ t ≤ d)) := by omega

variable {I X Y : Type} (o : X → I → Bool)

def path (x : X) : Tree I Y → List I
  | leaf _ => []
  | ask i u v => i :: (if o x i then path x v else path x u)

def early (x : X) : Tree I Y → List I
  | leaf _ => []
  | ask i u v =>
    if max (depth u) (depth v) > 0 then
      i :: (if o x i then early x v else early x u)
    else []

theorem lengths (x : X) (t : Tree I Y) :
    (path o x t).length ≤ depth t ∧ (early o x t).length + 1 ≤ max 1 (depth t) := by
  induction t with
  | leaf => simp [path,early,depth]
  | ask i u v hu hv =>
    by_cases b : max (depth u) (depth v) > 0 <;>
      cases a : o x i <;> simp [path,early,depth,b,a] <;> omega

theorem separates (t : Tree I Y) {x y : X} {k : I} (delta : ∀ j, j ≠ k → o x j = o y j)
    (ne : run o x t ≠ run o y t) : k ∈ path o x t := by
  induction t with
  | leaf => exact False.elim (ne rfl)
  | ask i u v hu hv =>
    by_cases h : i = k
    · simp [path,h]
    cases e : o x i <;> simp [run,path,e,← delta i h] at ne ⊢
    · exact .inr (hu ne)
    · exact .inr (hv ne)

theorem twoLevels (t : Tree I Y) {x y z : X} {k : I}
    (delta : ∀ j, j ≠ k → o x j = o y j)
    (matchPath : ∀ j, j ∈ path o x t → o z j = o y j)
    (ne : run o x t ≠ run o y t) (diff : run o z t ≠ run o y t) :
    k ∈ early o x t := by
  induction t with
  | leaf => exact False.elim (ne rfl)
  | ask i u v hu hv =>
    have root := matchPath i (by simp [path])
    have lt : max (depth u) (depth v) > 0 := by
      cases u <;> cases v <;> simp_all [depth,run]
    by_cases h : i = k
    · simp [early,lt,h]
    cases e : o x i <;> simp [run,path,early,lt,e,root,← delta i h] at ne diff matchPath ⊢
    · exact .inr (hu matchPath ne diff)
    · exact .inr (hv matchPath ne diff)

/- A baseline x and m individually necessary questions. For each question k
there is also a third input z agreeing with its challenge y on the whole
mandatory list, yet having a different answer. Even an adaptive tree needs
one more question than the number of mandatory ones. -/
theorem extraQuestion (t : Tree I Y) (ks : List I) (uniq : ks.Nodup)
    (someKey : ks.length > 0) (x : X)
    (chall : ∀ k, k ∈ ks → ∃ y z,
       (∀ j, j ≠ k → o x j = o y j) ∧ (∀ j, j ∈ ks → o z j = o y j) ∧
       run o x t ≠ run o y t ∧ run o z t ≠ run o y t) : ks.length < depth t := by
  have all : ks ⊆ path o x t := by
    intro i h
    obtain ⟨_,_,e,_,diff,_⟩ := chall i h
    exact separates o t e diff
  obtain ⟨p,q⟩ := lengths o x t
  by_cases f : ∃ j, j ∈ path o x t ∧ j ∉ ks
  · obtain ⟨j,h,absent⟩ := f
    have list : (j::ks).Nodup := List.nodup_cons.mpr ⟨absent,uniq⟩
    have part : (j::ks) ⊆ path o x t := by
      intro k a
      rcases List.mem_cons.mp a with e|r
      · exact e.symm ▸ h
      · exact all r
    have := list.length_le_of_subset part
    simp only [List.length_cons] at this
    omega
  · have sub : ks ⊆ early o x t := by
      intro i a
      obtain ⟨y,z,e,r,d,g⟩ := chall i a
      apply twoLevels o t e _ d g
      exact fun j u => r j (Classical.byContradiction (fun b => f ⟨j,u,b⟩))
    have := uniq.length_le_of_subset sub
    omega

#print axioms positive
#print axioms enough
#print axioms twoTests
#print axioms nextSurvives
#print axioms clipTail
#print axioms splits
#print axioms collision
#print axioms disjoint
#print axioms separates
#print axioms twoLevels
#print axioms extraQuestion
end Timing
