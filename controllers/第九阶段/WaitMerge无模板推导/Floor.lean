import Shadow
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

def baseView (A : I → Prop) (x : Counts I) :=
  N.valid x ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, x i = 0 ∨ ∃ a, A a ∧ x i = x a - N.d i a

omit [DecidableEq I] in
theorem base_zero (A : I → Prop) : N.baseView A (fun _ => 0) :=
  ⟨fun i j => by simpa using N.pos i j,fun _ => by simp,fun _ => .inl rfl⟩

omit [DecidableEq I] in
theorem base_least {A : I → Prop} {x y : Counts I} (h : N.baseView A x)
    (v : N.valid y) (z : ∀ i, 0 ≤ y i) (vis : frozen A x y) (i : I) :
    x i ≤ y i := by
  rcases h.2.2 i with e|⟨a,aa,e⟩
  · rw [e]; exact z i
  have eq:=vis a aa
  have u:=v i a
  omega

theorem base_next {A : I → Prop} {x : Counts I} {j : I} (h : N.baseView A x)
    (aj : A j) (p : N.projected A x j) : N.baseView A (step (N.liftStep x j) j) := by
  let y:=N.liftStep x j
  have keep:=N.lift_frozen.mpr p
  have here : step y j j=x j + 1 := by simp [step,y,liftStep]
  refine ⟨(N.step_valid (N.lift_valid h.1 j)).mpr (N.lift_ready x j),?_,?_⟩
  · intro i
    have a:=h.2.1 i
    have b:=N.lift_ge x j i
    unfold step
    split <;> omega
  intro i
  by_cases ij : i=j
  · subst i
    exact .inr ⟨j,aj,by simp [N.zero]⟩
  have exp : step y j i=max (x i) (x j+1-N.d i j) := by simp [y,step,liftStep,ij]
  change step y j i=0 ∨ ∃ a, A a ∧ step y j i=step y j a-N.d i a
  by_cases active : x i≤x j+1-N.d i j
  · exact .inr ⟨j,aj,by omega⟩
  have eq : step y j i=x i := by omega
  rcases h.2.2 i with z | ⟨a,aa,r⟩
  · exact .inl (eq.trans z)
  by_cases e : a=j
  · subst a; omega
  have same : step y j a=x a := by simpa [step,e] using keep a aa
  exact .inr ⟨a,aa,by omega⟩

theorem fill_visible {A : I → Prop} {x y : Counts I} (h : N.baseView A x)
    (v : N.valid y) (z : ∀ i, 0 ≤ y i) (vis : frozen A x y) : N.Walk x y :=
  N.more h.1 v (N.base_least h v z vis)

omit [DecidableEq I] in
theorem max_valid {x y : Counts I} (v : N.valid x) (w : N.valid y) :
    N.valid (fun k => max (x k) (y k)) := by
  intro a b
  have u:=v a b
  have :=w a b
  dsimp only
  omega

/-- Realize any closed subset of the still outstanding blockers without
    moving any visible coordinate or touching the chosen public history. -/
theorem filter_replay {A U : I → Prop} {j : I} {x : Counts I} (v : N.valid x)
    (p : N.projected A x j) (h : N.feasibleSet A j U)
    (small : ∀ i, U i → N.before x i j) :
    ∃ y, N.Walk x y ∧ frozen A x y ∧ ∀ i, N.before y i j ↔ U i := by
  let y :=fun i => max (x i) (N.exactMask j U i + x j)
  have w : N.valid (fun i => N.exactMask j U i + x j) := by
    intro a b
    have :=N.exactMask_valid h a b
    dsimp only
    omega
  have eq : y j=x j := by simp [y,exactMask,N.zero]
  refine ⟨y, N.more v (N.max_valid v w) (fun i => by unfold y; omega),?_,?_⟩
  · intro i ai
    by_cases ij : i=j
    · exact ij ▸ eq
    have t:=p i ai ij
    have ni : ¬U i:=fun a=>h.2.1 i a ai
    simp [y,exactMask,ij,ni]
    omega
  intro i
  by_cases ij : i=j
  · subst i; simp [before,h.1]
  simp only [before,eq]
  by_cases a : U i
  · have b:=(small i a).2
    simp [y,exactMask,ij,a]
    omega
  simp [y,exactMask,ij,a]
  omega

end WM.Lag.Net
#print axioms WM.Lag.Net.base_zero
#print axioms WM.Lag.Net.base_least
#print axioms WM.Lag.Net.base_next
#print axioms WM.Lag.Net.fill_visible
#print axioms WM.Lag.Net.filter_replay

