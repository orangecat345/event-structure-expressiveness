import Hide
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

def via (j i k : I) := N.d i j = N.d i k + N.d k j
def miss (A : I → Prop) (j i : I) :=
  i ≠ j ∧ ∀ k, A k → k ≠ j → ¬N.via j i k

omit [DecidableEq I] in
theorem via_trans {j i k t : I} (u : N.via j i k) (v : N.via j k t) :
    N.via j i t := by
  have a:=N.tri i k t
  have b:=N.tri i t j
  unfold via at *
  omega

omit [DecidableEq I] in
theorem forward {x : Counts I} {j i k : I} (v : N.valid x)
    (h : N.before x i j) (d : N.via j i k) (kj : k≠j) :
    N.before x k j := by
  have a:=v i k
  have b:=v k j
  unfold via at d
  exact ⟨kj, by have := h.2; omega⟩

omit [DecidableEq I] in
theorem missed {A : I → Prop} {x : Counts I} {j i : I}
    (v : N.valid x) (p : N.projected A x j) (h : N.before x i j) :
    N.miss A j i := by
  refine ⟨h.1,?_⟩
  intro k ak kj d
  exact (Int.ne_of_lt (p k ak kj)) (N.forward v h d kj).2

omit [DecidableEq I] in
theorem miss_hidden {A : I → Prop} {j i : I} (h : N.miss A j i) : ¬A i :=
  fun ai => h.2 i ai h.1 (by simp [via,N.zero])

omit [DecidableEq I] in
theorem miss_up {A : I → Prop} {j i k : I} (u : N.miss A j i)
    (d : N.via j i k) (kj : k≠j) : N.miss A j k :=
  ⟨kj, fun t at' tj v => u.2 t at' tj (N.via_trans d v)⟩

def feasibleSet (A : I → Prop) (j : I) (U : I → Prop) :=
  ¬U j ∧ (∀ i, U i → ¬A i) ∧
  ∀ i k, U i → N.via j i k → k≠j → U k

noncomputable def exactMask (j : I) (U : I → Prop) : Counts I :=
  fun i => (if i=j ∨ U i then 0 else 1) - N.d i j

theorem exactMask_valid {A U : I → Prop} {j : I} (h : N.feasibleSet A j U) :
    N.valid (N.exactMask j U) := by
  intro i k
  have a:=N.tri i k j
  unfold exactMask
  split
  · split <;> omega
  · next nk =>
    split
    · next q =>
      have kj:=fun b : k=j => nk (.inl b)
      rcases q with e|is
      · subst i
        have z:=N.zero j
        have :=N.live k j kj
        omega
      · have r : ¬ N.via j i k := fun d => nk (.inr (h.2.2 i k is d kj))
        unfold via at r
        omega
    · omega

theorem exactMask_blocks {U : I → Prop} {j : I} (nj : ¬U j) (b : Int) (i : I) :
    N.before (fun k => N.exactMask j U k + b) i j ↔ U i := by
  by_cases ij : i=j
  · subst i; simp [before,nj]
  by_cases k : U i <;> simp [before,exactMask,N.zero,ij,k] <;> omega

/-- Exact spectrum of sets of hidden actions which still have to fire. -/
theorem shadow (A U : I → Prop) (j : I) :
    (∃ x, N.Walk (fun _ => 0) x ∧ N.projected A x j ∧
      ∀ i, N.before x i j ↔ U i) ↔ N.feasibleSet A j U := by
  constructor
  · rintro ⟨x,w,p,eq⟩
    have v:=N.walk_valid w (fun i k => by simpa using N.pos i k)
    refine ⟨fun u => ((eq j).mpr u).1 rfl,?_,?_⟩
    · exact fun i u => N.miss_hidden (N.missed v p ((eq i).mpr u))
    · exact fun i k u d kj => (eq k).mp (N.forward v ((eq i).mpr u) d kj)
  · intro h
    obtain ⟨b,w⟩:=N.translate (N.exactMask_valid h)
    have v:=N.walk_valid w (fun i k => by simpa using N.pos i k)
    refine ⟨_,w,?_,N.exactMask_blocks h.1 b⟩
    intro i ai ij
    have term:=v i j
    have ne : (N.exactMask j U j + b)-(N.exactMask j U i + b) ≠ N.d i j :=
      fun g => h.2.1 i ((N.exactMask_blocks h.1 b i).mp ⟨ij,g⟩) ai
    dsimp only at term ⊢
    omega

theorem simultaneous (A : I → Prop) (j : I) :
    (∃ x, N.Walk (fun _ => 0) x ∧ N.projected A x j ∧
      ∀ i, N.before x i j ↔ N.miss A j i) :=
  (N.shadow A _ j).mpr ⟨fun u => u.1 rfl,fun _ => N.miss_hidden,
    fun _ _ u d kj => N.miss_up u d kj⟩

theorem instantaneous (A : I → Prop) (j : I) :
    (∀ x, N.Walk (fun _ => 0) x → (N.projected A x j ↔ N.ready x j)) ↔
      ∀ i, N.cover i j → A i := by
  constructor
  · intro h i c
    obtain ⟨x,w,p,g⟩:=N.simultaneous A j
    have r:=(h x w).mp p i c.1
    apply Classical.byContradiction
    intro nai
    have m : N.miss A j i := by
      refine ⟨c.1,?_⟩
      intro k ak kj d
      have ki : k≠i := fun z => nai (z ▸ ak)
      exact (Int.ne_of_lt (c.2 k ki kj)) d
    exact (Int.ne_of_lt r) ((g i).mpr m).2
  · intro h x w
    have v:=N.walk_valid w (fun i k => by simpa using N.pos i k)
    exact ⟨fun p => (N.reduced v j).mpr (fun i c => p _ (h i c) c.1),fun p i _ => p i⟩

end WM.Lag.Net
#print axioms WM.Lag.Net.missed
#print axioms WM.Lag.Net.exactMask_valid
#print axioms WM.Lag.Net.shadow
#print axioms WM.Lag.Net.simultaneous
#print axioms WM.Lag.Net.instantaneous

