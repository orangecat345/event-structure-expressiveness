import Std
/-!
Decision by pairwise order comparisons.
X is the set of admitted histories, I the observable comparisons.
Two histories joined by Edge differ in exactly one comparison.
No adjacency of words or closure of guards is assumed at this layer.
-/
namespace OrderDecision

variable {X I Y : Type}
variable (o : X → I → Bool)

def Agree (p : I → Prop) (x y : X) := ∀ i, p i → o x i = o y i

def Edge (x y : X) (i : I) :=
  o x i ≠ o y i ∧ ∀ j, j ≠ i → o x j = o y j

def Works (f : X → Y) (p : I → Prop) :=
  ∀ x y, Agree o p x y → f x = f y

def Critical (f : X → Y) (i : I) :=
  ∃ x y, Edge o x y i ∧ f x ≠ f y

inductive Walk (p : I → Prop) : X → X → Prop
  | same (x) : Walk p x x
  | more {x z y i} : Edge o x z i → ¬p i → Walk p z y → Walk p x y

def Connected :=
  ∀ p x y, Agree o p x y → Walk o p x y

def Greedy :=
  ∀ x y, x ≠ y → ∃ i z, o x i ≠ o y i ∧ Edge o x z i

def Least (f : X → Y) (p : I → Prop) :=
  Works o f p ∧ ∀ q, Works o f q → ∀ i, p i → q i

theorem required {p : I → Prop} {f : X → Y} (ok : Works o f p)
    {i : I} (c : Critical o f i) : p i := by
  obtain ⟨x,y,⟨_,off⟩,bad⟩ := c
  apply Classical.byContradiction
  intro h
  apply bad
  apply ok
  intro j hj
  exact off j (fun a => h (a ▸ hj))

theorem intersection (ext : ∀ x y, (∀ i, o x i = o y i) → x = y)
    (f : X → Y) (i : I) :
    Critical o f i ↔ ∀ p, Works o f p → p i := by
  constructor
  · intro c p ok
    exact required o ok c
  · intro h
    apply Classical.byContradiction
    intro no
    apply h (fun j => j ≠ i) _ rfl
    intro x y off
    by_cases a : o x i = o y i
    · have b := ext x y (by
        intro j
        by_cases e : j = i
        · exact e.symm ▸ a
        · exact off j e)
      exact congrArg f b
    · exact Classical.byContradiction (fun bad => no ⟨x,y,⟨a,off⟩,bad⟩)

theorem edge_rev {x y : X} {i : I} (h : Edge o x y i) : Edge o y x i :=
  ⟨Ne.symm h.1,fun j e => (h.2 j e).symm⟩

theorem fromWalk {p : I → Prop} {f : X → Y}
    (h : ∀ i, Critical o f i → p i) {x y : X} (w : Walk o p x y) :
    f x = f y := by
  induction w with
  | same => rfl
  | @more x z y i e free _ ih =>
    have a : f x = f z := Classical.byContradiction (fun d => free (h i ⟨x,z,e,d⟩))
    exact a.trans ih

theorem criterion (g : Connected o) (f : X → Y) (p : I → Prop) :
    Works o f p ↔ ∀ i, Critical o f i → p i :=
  ⟨fun h _ c => required o h c, fun h x y e => fromWalk o h (g p x y e)⟩

theorem leastSet (g : Connected o) (f : X → Y) : Least o f (Critical o f) := by
  constructor
  · exact (criterion o g f _).2 (fun _ h => h)
  · exact fun p => (criterion o g f p).1

theorem binaryCompleteness :
    Connected o ↔ ∀ f : X → Prop, Works o f (Critical o f) := by
  constructor
  · exact fun g f => (leastSet o g f).1
  · intro test p x y eq
    let g := fun z => Walk o p z y
    have k : g x = g y := by
      apply test
      intro i c
      apply eq
      obtain ⟨a,b,e,d⟩ := c
      apply Classical.byContradiction
      intro np
      apply d
      exact propext ⟨fun ha => Walk.more (edge_rev o e) np ha,
        fun hb => Walk.more e np hb⟩
    exact Eq.mpr k (Walk.same y)

theorem firstCorrection (g : Connected o) : Greedy o := by
  intro x y ne
  let p i := o x i = o y i
  have path : Walk o p x y := g p x y (fun _ t => t)
  cases path with
  | same => exact False.elim (ne rfl)
  | more e h _ => exact ⟨_,_,h,e⟩

def gap (x y : X) (li : List I) : Nat :=
  match li with
  | [] => 0
  | i::l => (if o x i = o y i then 0 else 1) + gap x y l

theorem closer {x y z : X} {i : I} (e : Edge o x z i)
    (d : o x i ≠ o y i) (li : List I) :
    gap o z y li ≤ gap o x y li ∧ (i ∈ li → gap o z y li < gap o x y li) := by
  have a : o z i = o y i := by
    have b := e.1
    cases u : o x i <;> cases v : o y i <;> cases w : o z i <;> simp_all
  induction li with
  | nil => simp [gap]
  | cons j l ih =>
    by_cases t : j = i
    · subst j
      simp [gap,a,d]
      omega
    · rw [gap,gap, e.2 j t]
      constructor
      · exact Nat.add_le_add_left ih.1 _
      · intro h
        have sub := ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm t))
        omega

theorem connectedOfGreedy (g : Greedy o) (li : List I) (all : ∀ i, i ∈ li) :
    Connected o := by
  intro p x y agree
  suffices aux : ∀ n (a : X), gap o a y li ≤ n → Agree o p a y → Walk o p a y by
    exact aux _ x (Nat.le_refl _) agree
  intro n
  induction n with
  | zero =>
    intro a bound _
    by_cases h : a = y
    · subst a
      exact Walk.same y
    obtain ⟨i,z,d,e⟩ := g a y h
    have := (closer o e d li).2 (all i)
    omega
  | succ n ih =>
    intro a bound eq
    by_cases h : a = y
    · subst a
      exact Walk.same y
    obtain ⟨i,z,d,e⟩ := g a y h
    have dec := (closer o e d li).2 (all i)
    have free : ¬p i := fun hi => d (eq i hi)
    apply Walk.more e free
    apply ih z (by omega)
    intro j hj
    exact (e.2 j (fun b => free (b ▸ hj))).symm.trans (eq j hj)

theorem generalTest (li : List I) (all : ∀ i, i ∈ li) :
    Greedy o ↔ ∀ f : X → Prop, Works o f (Critical o f) :=
  ⟨fun g => (binaryCompleteness o).1 (connectedOfGreedy o g li all),
   fun h => firstCorrection o ((binaryCompleteness o).2 h)⟩

theorem coarsen {f : X → Y} {i : I} {Z : Type} (g : Y → Z)
    (h : Critical o (g ∘ f) i) : Critical o f i := by
  obtain ⟨x,y,e,ne⟩ := h
  exact ⟨x,y,e,fun t => ne (congrArg g t)⟩

theorem pair {f : X → Y} {i : I} {Z : Type} {g : X → Z} :
    Critical o (fun x => (f x,g x)) i ↔ Critical o f i ∨ Critical o g i := by
  constructor
  · rintro ⟨x,y,e,t⟩
    by_cases h : f x = f y
    · exact Or.inr ⟨x,y,e,fun k => t (Prod.ext h k)⟩
    · exact Or.inl ⟨x,y,e,h⟩
  · rintro (⟨x,y,e,h⟩|⟨x,y,e,h⟩)
    · exact ⟨x,y,e,fun eq => h (congrArg Prod.fst eq)⟩
    · exact ⟨x,y,e,fun eq => h (congrArg Prod.snd eq)⟩
end OrderDecision

namespace OrderDecision
#print axioms required
#print axioms intersection
#print axioms criterion
#print axioms leastSet
#print axioms binaryCompleteness
#print axioms firstCorrection
#print axioms closer
#print axioms connectedOfGreedy
#print axioms generalTest
#print axioms coarsen
#print axioms pair
end OrderDecision
