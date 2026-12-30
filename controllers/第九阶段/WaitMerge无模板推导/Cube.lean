import Counting

/- Rigidity of one-bit maps of a full cube. No designated owner. -/
namespace WM.Cube
variable {n m : Nat}

def flip (i : Fin n) (x : Word n) : Word n :=
  fun j => if j=i then !x j else x j

def Adj (x y : Word n) := ∃ i, y=flip i x

@[simp] theorem atI (i : Fin n) (x : Word n) : flip i x i = !x i := by simp [flip]
theorem away {i j : Fin n} (h : j≠i) (x : Word n) : flip i x j=x j := by simp [flip,h]
@[simp] theorem twice (i : Fin n) (x : Word n) : flip i (flip i x)=x := by
  funext j; by_cases eq : j=i <;> simp [flip,eq]
theorem commute (i j : Fin n) (x : Word n) : flip i (flip j x)=flip j (flip i x) := by
  funext k
  by_cases a : k=i <;> by_cases b : k=j <;> simp [flip,a,b] <;> grind

theorem unique {i j : Fin n} {x : Word n} (e : flip i x=flip j x) : i=j := by
  by_cases a : i=j
  · assumption
  · have h := congrFun e i
    simp [flip,a] at h

theorem distinct {x y : Word n} (h : Adj x y) : x≠y := by
  obtain ⟨i,rfl⟩ := h
  intro eq
  have v := congrFun eq i
  simp at v

theorem reverse {x y : Word n} (h : Adj x y) : Adj y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,by simp⟩

theorem opposite {i j k l : Fin n} (x : Word n) (ne : i≠j)
    (sq : flip k (flip j x)=flip l (flip i x)) (different : flip k (flip j x)≠x) :
    k=i := by
  have li : l≠i := by
    intro he; subst l; simp [sq] at different
  apply Classical.byContradiction
  intro ki
  have h := congrFun sq i
  simp [away (Ne.symm ki),away (Ne.symm li),away ne] at h

/-- Connectivity without enumerating permutations. -/
theorem constant {X : Type} (f : Word n → X)
    (localEq : ∀ x i, f (flip i x)=f x) (x y : Word n) : f x=f y := by
  have aux : ∀ (l : List (Fin n)) (u : Word n),
      (∀ j, u j ≠ y j → j ∈ l) → f u=f y := by
    intro l
    induction l with
    | nil =>
      intro u dif
      have eq : u=y := by
        funext j
        exact Classical.byContradiction (fun w => List.not_mem_nil (dif j w))
      rw [eq]
    | cons i l ih =>
      intro u dif
      by_cases e : u i=y i
      · exact ih u (fun j ne => (List.mem_cons.mp (dif j ne)).resolve_left
          (fun he => ne (he.symm ▸ e)))
      · rw [←localEq u i]
        apply ih
        intro j h
        have ji : j≠i := by
          intro a;subst j
          cases b : u i <;> cases c : y i <;> simp_all
        exact (List.mem_cons.mp (dif j (by simpa [away ji] using h))).resolve_left ji
  exact aux (List.finRange n) x (fun j _ => List.mem_finRange j)

structure Chart (n m : Nat) where
  key : Word n → Word m
  inj : Function.Injective key
  step : ∀ x i, Adj (key x) (key (flip i x))

namespace Chart
variable (c : Chart n m)
noncomputable def dir (x : Word n) (i : Fin n) := (c.step x i).choose
theorem turn (x : Word n) (i : Fin n) : c.key (flip i x)=flip (c.dir x i) (c.key x) :=
  (c.step x i).choose_spec

theorem dirInj (x : Word n) : Function.Injective (c.dir x) := by
  intro i j h
  apply unique (x:=x)
  apply c.inj
  rw [c.turn,c.turn x j,h]

theorem rigid (x y : Word n) (i : Fin n) : c.dir x i = c.dir y i := by
  refine constant (fun z => c.dir z i) ?_ x y
  intro z j
  change c.dir (flip j z) i = c.dir z i
  by_cases h : i=j
  · subst j
    apply unique (x:=c.key (flip i z))
    rw [←c.turn,twice,c.turn z i,twice]
  · have square : flip (c.dir (flip j z) i) (flip (c.dir z j) (c.key z)) =
        flip (c.dir (flip i z) j) (flip (c.dir z i) (c.key z)) := by
      rw [←c.turn,←c.turn,←c.turn,←c.turn,commute i j]
    refine opposite (c.key z) (fun eq => h (c.dirInj z eq)) square ?_
    rw [←c.turn,←c.turn]
    intro eq
    have same := congrArg (flip i) (c.inj eq)
    rw [twice] at same
    exact h (unique same.symm)

def origin (n : Nat) : Word n := fun _ => false

theorem signal (x : Word n) (i : Fin n) :
    c.key x (c.dir (origin n) i) = (c.key (origin n) (c.dir (origin n) i) ^^ x i) := by
  let a:=c.dir (origin n) i
  have eq : ∀ z j, (c.key (flip j z) a ^^ flip j z i) = (c.key z a ^^ z i) := by
    intro z j
    rw [c.turn,c.rigid z (origin n)]
    by_cases ji : j=i
    · subst j; simp [a]
    · have ne : a ≠ c.dir (origin n) j := fun h => ji (c.dirInj _ h.symm)
      rw [away ne,away (Ne.symm ji)]
  have b:=constant (fun z => c.key z a ^^ z i) eq x (origin n)
  change c.key x a = (c.key (origin n) a ^^ x i)
  cases h : c.key x a <;> cases g : x i <;> cases k : c.key (origin n) a <;>
    simp [h,g,k,show origin n i=false from rfl] at b ⊢

theorem common {a : Fin m} (unused : ∀ i, c.dir (origin n) i ≠ a) (x : Word n) :
    c.key x a=c.key (origin n) a := by
  refine constant (fun z => c.key z a) ?_ x (origin n)
  intro z j
  change c.key (flip j z) a=_
  rw [c.turn,c.rigid z (origin n),away (Ne.symm (unused j))]
end Chart
end WM.Cube
#print axioms WM.Cube.Chart.rigid
#print axioms WM.Cube.Chart.signal

