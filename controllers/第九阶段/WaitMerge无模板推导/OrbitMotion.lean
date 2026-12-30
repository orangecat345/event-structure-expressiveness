import LagGate
import Cube
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

def fit (N : Net I) (x : Counts I) := N.valid x ∧ ∀ i, 0≤x i

theorem stays (a : fit N x) (r : N.ready x i) : fit N (step x i) := by
  refine ⟨(N.step_valid a.1).mpr r,?_⟩
  intro u
  have :=a.2 u
  unfold step
  split <;> omega

omit [DecidableEq I] in
theorem together (a : fit N x) (b : fit N y) :
    fit N (fun i => min (x i) (y i)) := by
  constructor
  · intro i j
    have := a.1 i j
    have := b.1 i j
    dsimp only
    omega
  intro i
  have :=a.2 i
  have :=b.2 i
  dsimp only
  omega

theorem steady (r : N.ready x i) (ne : i≠j) : N.ready (step x j) i := by
  intro k ki
  have := r k ki
  simp [step,ne]
  split <;> omega

/-- No ownership, locality of direction selection or reset polarity is assumed.
    A single address per absolute count vector, possibly different from one
    period to the next. The step is deterministic from the full address. -/
structure Board (N : Net I) (m : Nat) where
  code : Counts I → Word m
  pins : I → List (Fin m)
  nd : ∀ j, (pins j).Nodup
  dir : Counts I → I → Fin m
  gate : ∀ {x y}, fit N x → fit N y → ∀ j,
    (∀ c ∈ pins j, code x c=code y c) → (N.ready x j ↔ N.ready y j)
  move : ∀ {x i}, fit N x → N.ready x i → code (step x i) = flip (dir x i) (code x)
  same : ∀ {x y i}, fit N x → fit N y → N.ready x i → code x=code y →
    code (step x i)=code (step y i)

variable (B : Board N m)

theorem follows (h : N.Walk x z) (u : fit N x) (v : fit N y) (eq : B.code x=B.code y) :
    ∃ w, N.Walk y w ∧ fit N w ∧ B.code z=B.code w ∧ ∀ i, z i-x i=w i-y i := by
  induction h generalizing y with
  | refl => exact ⟨_,.refl,v,eq,by simp⟩
  | @add x z i p _ ih =>
    have r := (B.gate u v i fun c _ => congrFun eq c).mp p
    obtain ⟨w,a,b,c,d⟩:=ih (stays u p) (stays v r) (B.same u v p eq)
    refine ⟨_,.add r a,b,c,?_⟩
    intro j
    have := d j
    by_cases l : j=i <;> simp [step,l] at * <;> omega

theorem distinguish (u : fit N x) (v : fit N y) (eq : B.code x=B.code y) (i j : I) :
    x i-x j=y i-y j := by
  have le {x y : Counts I} (u : fit N x) (v : fit N y) (e : B.code x=B.code y) :
      x i-x j≤y i-y j := by
    obtain ⟨z,h,k,t⟩:=(N.avoidance u.1 i j).2
    obtain ⟨w,_,b,_,d⟩:=follows B h u v e
    have a:=d i
    have c:=d j
    have g:=b.1 i j
    omega
  exact Int.le_antisymm (le u v eq) (le v u eq.symm)

/-- The hypothesis rules out a two-action square whose diagonal may
    return to the original semantic future. -/
def spare (I : Type) := ∀ i j : I, ∃ k, k≠i ∧ k≠j

theorem noncancel (big : spare I) (u : fit N x) (r : N.ready x i)
    (t : N.ready (step x i) j) : B.code (step (step x i) j) ≠ B.code x := by
  intro eq
  obtain ⟨k,a,b⟩:=big i j
  have h:=distinguish B (stays (stays u r) t) u eq i k
  by_cases ne : i=j <;> simp [step,a,b,ne] at h <;> omega

theorem fork (u : fit N x) (r : N.ready x i) (s : N.ready x j) (ne : i≠j) :
    B.dir x i ≠ B.dir x j := by
  intro eq
  have a : B.code (step x i)=B.code (step x j) := by rw [B.move u r,B.move u s,eq]
  have b:=distinguish B (stays u r) (stays u s) a i j
  simp [step,ne,Ne.symm ne] at b
  omega

theorem parallel (big : spare I) (u : fit N x) (r : N.ready x i) (s : N.ready x j)
    (ne : i≠j) : B.dir (step x j) i=B.dir x i := by
  have a : step (step x j) i=step (step x i) j := by
    funext k
    unfold step
    split <;> split <;> grind
  have t:=steady r ne
  have z:=steady s (Ne.symm ne)
  have e:=congrArg B.code a
  have b:=noncancel B big u s t
  rw [B.move (stays u s) t,B.move (stays u r) z,B.move u s,B.move u r] at e
  rw [B.move (stays u s) t,B.move u s] at b
  exact opposite _ (fork B u r s ne) e b

theorem chain (big : spare I) (h : N.Walk x y) (u : fit N x)
    (r : N.ready x i) (ki : x i=y i) : B.dir x i=B.dir y i := by
  have grow {x y : Counts I} (w : N.Walk x y) : x i≤y i := by
    induction w with
    | refl => exact Int.le_refl _
    | @add a b j _ _ ih => by_cases e : i=j <;> simp [step,e] at * <;> omega
  induction h with
  | refl => rfl
  | @add a b j s w ih =>
    have ne : i≠j := by
      have t:=grow w
      intro e
      simp [step,e] at t ki
      omega
    exact (parallel B big u r s ne).symm.trans
      (ih (stays u s) (steady r ne) (by simpa [step,ne]))

theorem byCount (big : spare I) (u : fit N x) (v : fit N y) (r : N.ready x i)
    (s : N.ready y i) (e : x i=y i) : B.dir x i=B.dir y i := by
  let w : Counts I:= fun k => min (x k) (y k)
  have f : fit N w:=together u v
  have a : w i=x i := by simp [w,e]
  have t : N.ready w i := by
    intro j ne
    have :=r j ne
    have :=s j ne
    unfold w at *
    omega
  exact (chain B big (N.more f.1 u.1 (fun _ => Int.min_le_left _ _)) f t a).symm.trans
        (chain B big (N.more f.1 v.1 (fun _ => Int.min_le_right _ _)) f t (a.trans e))
end WM.Orbit
#print axioms WM.Orbit.distinguish
#print axioms WM.Orbit.noncancel
#print axioms WM.Orbit.fork
#print axioms WM.Orbit.parallel
#print axioms WM.Orbit.chain
#print axioms WM.Orbit.byCount

