import OrbitFan
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Returns WM.Cube
namespace Fan
variable {J K : Type} [DecidableEq J] [DecidableEq K] {m : Nat}
    {D : K → J → Bool} {l : List (Ev J K)} {al : ∀ a, a∈l}
variable (B : Board (graph D l al) m) (big : spare (Ev J K)) (small : sharp B)
    (two : ∃ x y : K, x≠y)

include big small two
theorem apart : Function.Injective (owner B) := by
  have bt (i : J) (b : K) : owner B (.input i) ≠ owner B (.back b) := by
    have u:=differs B big small two i b 1 (by decide)
    rw [fixedInput B big small two i 1 (by decide)] at u
    exact u
  have ip (i : J) : owner B (.input i) ≠ owner B .post :=
    (inputPost B big i (t:=0) (by decide)).2
  have pb (b : K) : owner B .post ≠ owner B (.back b) := by
    have u : (graph D l al).cover .post (.back b) := (backOnly b).1
    simpa [owner,graph,dist] using (colors B big u (t:=0) (by simp [graph,dist])).2.2
  intro a b e
  by_cases eq : a=b
  · exact eq
  apply False.elim
  cases a <;> cases b
  · have ne := eq
    simp only [Ev.input.injEq] at ne
    exact coexist B big eq (t:=0) (u:=0) (by decide) (by decide)
      (by simp [graph,dist,Ne.symm ne]) (by simp [graph,dist,ne]) e
  · exact ip _ e
  · exact bt _ _ e
  · exact ip _ e.symm
  · exact eq rfl
  · exact pb _ e
  · exact bt _ _ e.symm
  · exact pb _ e.symm
  have ne:=eq
  simp only [Ev.back.injEq] at ne
  exact coexist B big eq (t:=0) (u:=0) (by decide) (by decide)
    (by simp [graph,dist,Ne.symm ne]) (by simp [graph,dist,ne]) e
end Fan

variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} (B : Board N m)

def delta (B : Board N m) (i : I) (x : Counts I) : Int :=
  if B.code x (owner B i)=B.code (fun _ => 0) (owner B i) then 0 else 1

theorem phase (big : spare I) (f : ∀ i, fixed B i) (inj : Function.Injective (owner B))
    {y : Counts I} (v : fit N y) (j : I) : delta B j y=y j%2 := by
  have aux {x z : Counts I} (h : N.Walk x z) (u : fit N x) (a : delta B j x=x j%2) :
      delta B j z=z j%2 := by
    induction h with
    | refl => exact a
    | @add x z i r _ ih =>
      refine ih (stays u r) ?_
      unfold delta at a ⊢
      rw [B.move u r,dedicatedMove B big f u r]
      by_cases e : j=i
      · subst i
        rw [atI]
        simp only [step,ite_true]
        cases b : B.code x (owner B j) <;>
            cases c : B.code (fun _ => 0) (owner B j) <;>
            simp [b,c] at a ⊢ <;> omega
      have k : owner B j≠owner B i := fun b => e (inj b)
      rw [away k]
      simpa [step,e] using a
  exact aux (N.reach v.1 v.2) ⟨fun i j => by simpa using N.pos i j,fun _ => Int.le_refl _⟩
    (by simp [delta])

theorem untouched (big : spare I) (f : ∀ i, fixed B i)
    {y : Counts I} (v : fit N y) (k : Fin m) (unused : ∀ j, k≠owner B j) :
    B.code y k=B.code (fun _ => 0) k := by
  have aux {x z : Counts I} (h : N.Walk x z) (u : fit N x) : B.code z k=B.code x k := by
    induction h with
    | refl => rfl
    | @add x y i r _ ih =>
      rw [ih (stays u r),B.move u r,dedicatedMove B big f u r,away (unused i)]
  exact aux (N.reach v.1 v.2) ⟨fun i j => by simpa using N.pos i j,fun _ => Int.le_refl _⟩

theorem consensus (big : spare I) (f : ∀ i, fixed B i) (inj : Function.Injective (owner B))
    (unit : ∀ j, N.one j) {x : Counts I} (v : fit N x) (j : I) :
    N.ready x j ↔ ∀ i, N.cover i j →
      (delta B j x - delta B i x)%2=(N.d i j-1)%2 := by
  rw [N.realization (unit j) _ v.1]
  have eq (i : I) : (delta B j x - delta B i x)%2=(x j-x i)%2 := by
    rw [phase B big f inj v,phase B big f inj v]
    omega
  simp only [eq]
end WM.Orbit
#print axioms WM.Orbit.Fan.apart
#print axioms WM.Orbit.phase
#print axioms WM.Orbit.untouched
#print axioms WM.Orbit.consensus

