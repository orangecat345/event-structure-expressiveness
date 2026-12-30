import Std

/- A finite set of names and its shortest nonnegative differences. No
   input, acknowledgement, barrier or output role occurs in this file. -/
namespace WM.Lag

structure Net (I : Type) where
  names : List I
  all : ∀ i, i ∈ names
  d : I → I → Int
  zero : ∀ i, d i i = 0
  pos : ∀ i j, 0 ≤ d i j
  tri : ∀ i k j, d i j ≤ d i k + d k j
  live : ∀ i j, i ≠ j → 0 < d i j + d j i

variable {I : Type} [DecidableEq I]
abbrev Counts (I : Type) := I → Int

def step (x : Counts I) (j : I) : Counts I :=
  fun i => if i=j then x i + 1 else x i

namespace Net
variable (N : Net I)

def valid (x : Counts I) := ∀ i j, x j - x i ≤ N.d i j
def ready (x : Counts I) (j : I) := ∀ i, i ≠ j → x j - x i < N.d i j
def cover (i j : I) := i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → N.d i j < N.d i k + N.d k j
def before (x : Counts I) (i j : I) := i ≠ j ∧ x j - x i = N.d i j

theorem step_valid {x : Counts I} {j : I} (v : N.valid x) :
    N.valid (step x j) ↔ N.ready x j := by
  constructor
  · intro a i ne
    have h:=a i j
    simp [step,ne] at h
    omega
  · intro r i k
    have h:=v i k
    by_cases a : k=j
    · subst k
      by_cases b : i=j
      · simp [step,b,N.zero]
      · have t:=r i b
        simp [step,b]
        omega
    · by_cases b : i=j
      · simp only [step,ite_eq_right a,ite_eq_left b]
        omega
      simpa only [step,ite_eq_right a,ite_eq_right b] using h

omit [DecidableEq I] in
theorem before_trans {x : Counts I} (ok : N.valid x) :
    ∀ a b c, N.before x a b → N.before x b c → N.before x a c := by
  rintro a b c ⟨ne,h⟩ ⟨_,k⟩
  have t:=N.tri a b c
  have w:=ok a c
  refine ⟨?_,by omega⟩
  intro e
  subst c
  have z:=N.live a b ne
  omega

omit [DecidableEq I] in
theorem minimal (s : List I) (p : I → Prop) (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c) (irr : ∀ a, ¬r a a)
    (h : ∃ i ∈ s, p i) : ∃ i ∈ s, p i ∧ ∀ a ∈ s, p a → ¬r a i := by
  classical
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases t : ∃ b ∈ s, p b
    · obtain ⟨b,mb,pb,no⟩:=ih t
      by_cases g : p a ∧ r a b
      · refine ⟨a,by simp,g.1,?_⟩
        intro i mi pi
        rcases List.mem_cons.mp mi with e|e
        · subst i; exact irr a
        exact fun e' => no i e pi (trans i a b e' g.2)
      · refine ⟨b,List.mem_cons_of_mem _ mb,pb,?_⟩
        intro i mi pi
        rcases List.mem_cons.mp mi with e|e
        · subst i; exact fun e' => g ⟨pi,e'⟩
        exact no i e pi
    · obtain ⟨b,mb,pb⟩:=h
      rcases List.mem_cons.mp mb with e|e
      · subst b
        refine ⟨a,by simp,pb,?_⟩
        intro i mi pi
        rcases List.mem_cons.mp mi with u|u
        · subst i;exact irr a
        exact False.elim (t ⟨i,u,pi⟩)
      exact False.elim (t ⟨b,e,pb⟩)

omit [DecidableEq I] in
theorem reduced {x : Counts I} (v : N.valid x) (j : I) :
    N.ready x j ↔ ∀ i, N.cover i j → x j - x i < N.d i j := by
  refine ⟨fun h i c => h i c.1,?_⟩
  intro h i ne
  have a:=v i j
  apply Classical.byContradiction
  intro bad
  have root : ∃ i ∈ N.names, N.before x i j :=
    ⟨i,N.all i,ne,by omega⟩
  obtain ⟨u,_,⟨uj,b⟩,last⟩:=minimal N.names (fun i => N.before x i j)
    (fun i k => N.before x k i)
    (fun i k t m n => N.before_trans v t k i n m) (fun _ e => e.1 rfl) root
  have edge : N.cover u j := by
    refine ⟨uj,?_⟩
    intro k ku kj
    have t:=v u k
    have w:=v k j
    apply Classical.byContradiction
    intro z
    exact last k (N.all k) ⟨kj,by omega⟩ ⟨Ne.symm ku,by omega⟩
  have f:=h u edge
  omega

omit [DecidableEq I] in
theorem possible {x y : Counts I} (v : N.valid x) (w : N.valid y)
    (deficit : ∃ i, x i < y i) : ∃ i, x i < y i ∧ N.ready x i := by
  obtain ⟨i,h⟩:=deficit
  obtain ⟨j,_,g,no⟩:=minimal N.names (fun k => x k < y k) (N.before x)
    (N.before_trans v) (fun _ e => e.1 rfl) ⟨i,N.all i,h⟩
  refine ⟨j,g,?_⟩
  intro k ne
  have a:=w k j
  have b:=v k j
  apply Classical.byContradiction
  intro bad
  exact no k (N.all k) (by omega) ⟨ne,by omega⟩

inductive Walk (N : Net I) : Counts I → Counts I → Prop where
  | refl {x : Counts I} : Walk N x x
  | add {x y : Counts I} {i : I} : N.ready x i → Walk N (step x i) y → Walk N x y

def gap (s : List I) (x y : Counts I) : Nat := (s.map fun i => (y i - x i).toNat).sum

theorem less_gap {x y : Counts I} {i : I} (h : x i < y i)
    {s : List I} (p : i ∈ s) : gap s (step x i) y < gap s x y := by
  have weak (l : List I) : gap l (step x i) y ≤ gap l x y := by
    induction l with
    | nil => simp [gap]
    | cons a l ih =>
      simp only [gap, List.map_cons, List.sum_cons] at *
      unfold step at *
      split <;> omega
  induction s with
  | nil => simp at p
  | cons a l ih =>
    rcases List.mem_cons.mp p with e|e
    · subst a
      have z:=weak l
      simp [gap,step] at *
      omega
    · have z:=ih e
      simp only [gap,List.map_cons,List.sum_cons] at *
      unfold step at *
      split <;> omega

theorem more {x y : Counts I} (v : N.valid x) (w : N.valid y)
    (le : ∀ i, x i ≤ y i) : N.Walk x y := by
  by_cases p : ∃ i, x i < y i
  · obtain ⟨i,g,r⟩:=N.possible v w p
    refine .add r (more ((N.step_valid v).mpr r) w ?_)
    intro j
    unfold step
    have h:=le j
    split <;> grind
  · have eq : x=y := by
      funext i
      have z:=le i
      exact Int.le_antisymm z (Int.not_lt.mp (fun h => p ⟨i,h⟩))
    subst y
    exact .refl
termination_by gap N.names x y
decreasing_by exact less_gap g (N.all _)

theorem reach {y : Counts I} (w : N.valid y) (le : ∀ i, 0 ≤ y i) :
    N.Walk (fun _ => 0) y :=
  N.more (fun i j => by simpa using N.pos i j) w le

/-- Exact maximum of coordinate j attainable while i is held fixed. -/
theorem avoidance {x : Counts I} (ok : N.valid x) (i j : I) :
    (∀ y, N.valid y → y i=x i → y j-x j ≤ N.d i j + x i - x j) ∧
    (∃ y, N.Walk x y ∧ y i=x i ∧ y j-x j = N.d i j + x i - x j) := by
  constructor
  · intro y v h
    have :=v i j
    omega
  let y:=fun u => x i + N.d i u
  have w : N.valid y := by
    intro u k
    have h:=N.tri i u k
    unfold y
    omega
  refine ⟨y,N.more ok w ?_,by simp [y,N.zero],by unfold y; omega⟩
  intro k
  have h:=ok i k
  unfold y
  omega

end Net
end WM.Lag
#print axioms WM.Lag.Net.reduced
#print axioms WM.Lag.Net.more
#print axioms WM.Lag.Net.reach
#print axioms WM.Lag.Net.avoidance

