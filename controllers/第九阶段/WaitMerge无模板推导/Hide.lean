import LagGate
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

/-- Keep visible coordinates fixed while moving in the full net. -/
def projected (A : I → Prop) (x : Counts I) (j : I) :=
  ∀ i, A i → i ≠ j → x j - x i < N.d i j

def frozen (A : I → Prop) (x y : Counts I) :=
  ∀ i, A i → y i = x i

def liftStep (x : Counts I) (j : I) : Counts I :=
  fun i => if i=j then x i else max (x i) (x j + 1 - N.d i j)

theorem lift_valid {x : Counts I} (v : N.valid x) (j : I) :
    N.valid (N.liftStep x j) := by
  intro a b
  have ab:=v a b
  have tri:=N.tri a b j
  have zj:=N.zero j
  unfold liftStep
  by_cases aj : a=j
  · subst a
    by_cases bj : b=j
    · simp [bj,N.zero]
    have :=N.live b j bj
    simp [bj]
    omega
  · by_cases bj : b=j
    · subst b
      simp [aj]
      omega
    simp [bj,aj]
    omega

theorem lift_ge (x : Counts I) (j i : I) :
    x i ≤ N.liftStep x j i := by
  unfold liftStep
  split <;> omega

theorem lift_ready (x : Counts I) (j : I) :
    N.ready (N.liftStep x j) j := by
  intro i ij
  simp [liftStep,ij]
  omega

theorem lift_least {x y : Counts I} {j : I} (inc : ∀ i, x i ≤ y i)
    (g : N.ready y j) (i : I) : N.liftStep x j i ≤ y i := by
  have l:=inc i
  have m:=inc j
  unfold liftStep
  split
  · exact l
  · next ne => have := g i ne; omega

theorem lift_frozen {A : I → Prop} {x : Counts I} {j : I} :
    frozen A x (N.liftStep x j) ↔ N.projected A x j := by
  constructor
  · intro z i ai ne
    have := z i ai
    simp [liftStep,ne] at this
    omega
  · intro h i ai
    by_cases b : i=j
    · simp [liftStep,b]
    have := h i ai b
    simp [liftStep,b]
    omega

theorem lift_gap {x : Counts I} (v : N.valid x) (i j : I) :
    N.liftStep x j i = x i + if N.before x i j then 1 else 0 := by
  have := v i j
  by_cases b : i=j
  · simp [b,liftStep,before]
  simp [liftStep,b,before]
  split <;> omega

theorem walk_up {x y : Counts I} (path : N.Walk x y) (i : I) : x i ≤ y i := by
  induction path with
  | refl => exact Int.le_refl _
  | add _ _ ih => unfold step at ih; split at ih <;> omega

/-- Every projected step lifts from every representative. Its least
    pre-enabling endpoint is obtained by incrementing each blocker once. -/
theorem weak_step {A : I → Prop} {x : Counts I} {j : I} (aj : A j) (v : N.valid x) :
    N.projected A x j ↔
      ∃ y, N.Walk x y ∧ frozen A x y ∧ N.ready y j ∧
        ∀ z, N.Walk x z → N.ready z j → ∀ i, y i ≤ z i := by
  constructor
  · intro h
    exact ⟨_, N.more v (N.lift_valid v j) (N.lift_ge x j),
      N.lift_frozen.mpr h,N.lift_ready x j,
      fun _ path r => N.lift_least (N.walk_up path) r⟩
  · rintro ⟨y,_,u,r,_⟩ i ai ne
    rw [←u j aj,←u i ai]
    exact r i ne

/-- Even arbitrarily chosen hidden walks have bounded length. -/
theorem hidden_ceiling {A : I → Prop} {x y : Counts I} {j : I}
    (aj : A j) (v : N.valid x) (path : N.Walk x y) (h : frozen A x y) (i : I) :
    y i - x i ≤ N.d j i + x j - x i :=
  (N.avoidance v j i).1 y (N.walk_valid path v) (h j aj)

end WM.Lag.Net
#print axioms WM.Lag.Net.lift_valid
#print axioms WM.Lag.Net.lift_least
#print axioms WM.Lag.Net.lift_gap
#print axioms WM.Lag.Net.weak_step
#print axioms WM.Lag.Net.hidden_ceiling

