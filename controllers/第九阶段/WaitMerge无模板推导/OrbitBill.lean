import OrbitWide
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

theorem hasInput (N : Net I) (big : spare I) (j : I) : ∃ i, N.cover i j := by
  apply Classical.byContradiction
  intro b
  have v:=(N.step_valid (N.low_valid j)).mpr (N.low_ready j)
  have q : N.ready (step (N.low j) j) j :=
    (N.reduced v j).mpr fun i c => False.elim (b ⟨i,c⟩)
  obtain ⟨i,w,_⟩:=big j j
  have h:=q i w
  simp [step,Net.low,w] at h
  omega

omit [DecidableEq I] in
theorem addCompare {L : List I} {a b : I → Nat} (e : ∀ i, a i≤b i) :
    (L.map a).sum ≤ (L.map b).sum ∧
    ((L.map b).sum ≤ (L.map a).sum → ∀ i ∈ L, a i=b i) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have :=e i
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    obtain ⟨u,v⟩:=ih
    refine ⟨by omega,?_⟩
    rintro w j (rfl|g)
    · omega
    exact v (by omega) _ g

def tariff (B : Board N m) (L : List I) := (L.map fun i => (B.pins i).length).sum
def base (R : I → List I) (L : List I) := (L.map fun i => (R i).length+1).sum

theorem everySharp (B : Board N m) (big : spare I)
    (R : I → List I) (g : ∀ j, Incident N j (R j)) (L : List I) (all : ∀ i, i ∈ L) :
    base R L ≤ tariff B L ∧
    (tariff B L≤base R L → ∀ j, N.one j ∧ (B.pins j).length=(R j).length+1) := by
  obtain ⟨a,b⟩:=addCompare (L:=L) (a:=fun i => (R i).length+1)
    (b:=fun i => (B.pins i).length) (fun i => minimum B big (g i) (hasInput N big i))
  refine ⟨a,?_⟩
  intro k j
  have e:= (b k j (all j)).symm
  exact ⟨mustBeUnit B big (g _) (Nat.le_of_eq e),e⟩

end WM.Orbit
#print axioms WM.Orbit.hasInput
#print axioms WM.Orbit.addCompare
#print axioms WM.Orbit.everySharp

