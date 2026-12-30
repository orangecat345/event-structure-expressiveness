import OrbitBill
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

def clip (x : Counts I) : Counts I := fun i => max (x i) 0
def point (N : Net I) (j : I) (t : Int) := clip (mid N j t)
def beforePoint (N : Net I) (i j : I) (t : Int) := clip (pre N i j t)

omit [DecidableEq I] in
theorem clipFit (v : N.valid x) : fit N (clip x) := by
  constructor
  · intro i j
    have := N.pos i j
    have := v i j
    unfold clip
    omega
  intro i
  unfold clip
  omega

variable {t : Int}
theorem centerFit (N : Net I) (j : I) (t : Int) : fit N (point N j t) :=
  clipFit (shiftFits (N.low_valid j) _)

theorem centerEq (N : Net I) (j : I) (nt : 0≤t) : point N j t j=t := by
  simp [point,clip,mid,Net.low]
  omega

theorem centerReady (N : Net I) (j : I) (nt : 0≤t) : N.ready (point N j t) j := by
  intro k ne
  rw [centerEq N j nt]
  simp only [point,clip,mid,Net.low,ite_eq_right ne]
  omega

theorem leadFit (c : N.cover i j) (t : Int) : fit N (beforePoint N i j t) :=
  clipFit (shiftFits (N.hold_valid c) _)

theorem leadEq (c : N.cover i j) (u : N.d i j ≤ t) :
    beforePoint N i j t i=t-N.d i j := by
  simp [beforePoint,clip,pre,Net.hold,Net.low,c.1]
  omega

theorem leads (c : N.cover i j) (u : N.d i j ≤ t) :
    step (beforePoint N i j t) i=point N j t := by
  funext k
  by_cases e : k=i
  · subst k
    simp only [step,ite_true,leadEq c u]
    simp only [point,clip,mid,Net.low,ite_eq_right c.1]
    omega
  simp [step,beforePoint,clip,pre,Net.hold,e,point,mid]

theorem leadOpen (c : N.cover i j) (u : N.d i j ≤ t) :
    N.ready (beforePoint N i j t) i :=
  (N.step_valid (leadFit c _).1).mp (by rw [leads c u];exact (centerFit _ _ _).1)

theorem leadCloses (c : N.cover i j) (u : N.d i j ≤ t) : ¬N.ready (beforePoint N i j t) j := by
  intro r
  have a:=r i c.1
  have y:=N.pos i j
  rw [leadEq c u] at a
  simp [beforePoint,clip,pre,Net.hold,Net.low,Ne.symm c.1] at a
  omega

theorem centerCloses (c : N.cover i j) (u : N.d i j ≤ t) :
    ¬ N.ready (step (point N j t) j) j := by
  intro r
  have h:=r i c.1
  have :=N.pos i j
  simp [step,c.1,point,clip,mid,Net.low] at h
  omega

variable (B : Board N m)
def tone (B : Board N m) (i : I) (t : Int) := B.dir (point N i t) i

theorem localTone (big : spare I) (a : fit N x) (r : N.ready x i) :
    B.dir x i=tone B i (x i) :=
  byCount B big a (centerFit _ _ _) r (centerReady _ _ (a.2 i)) (centerEq _ _ (a.2 i)).symm

theorem reachAt (big : spare I) (c : N.cover i j) (u : N.d i j ≤ t) :
    B.code (beforePoint N i j t)=Cube.flip (tone B i (t-N.d i j)) (B.code (point N j t)) := by
  have a:=B.move (leadFit c _) (leadOpen c u)
  rw [leads c u,localTone B big (leadFit c _) (leadOpen c u),leadEq c u] at a
  rw [a,twice]

theorem colors (big : spare I) (c : N.cover i j) (u : N.d i j≤t) :
    tone B i (t-N.d i j) ∈ B.pins j ∧ tone B j t ∈ B.pins j ∧
    tone B i (t-N.d i j) ≠ tone B j t := by
  have a : 0≤t := Int.le_trans (N.pos _ _) u
  have v:=centerFit N j t
  have r:=centerReady N j a
  have q:=reachAt B big c u
  refine ⟨onPin B v (leadFit c _) r (leadCloses c u) q,
    onPin B v (stays v r) r (centerCloses c u) (B.move v r),?_⟩
  intro e
  have b : N.ready (step (beforePoint N i j t) i) j := by rw [leads c u];exact r
  have h:=noncancel B big (leadFit c _) (leadOpen c u) b
  rw [leads c u,B.move v r] at h
  exact h (by rw [q,e];rfl)

theorem distinctTone (big : spare I) {k : I} (c : N.cover i j) (a : N.cover k j)
    (u : N.d i j≤t) (v : N.d k j≤t)
    (s : tone B i (t-N.d i j)=tone B k (t-N.d k j)) : i=k := by
  apply Classical.byContradiction
  intro ne
  have e : B.code (beforePoint N i j t)=B.code (beforePoint N k j t) := by
    rw [reachAt B big c u,reachAt B big a v,s]
  have h:=distinguish B (leadFit c _) (leadFit a _) e i k
  rw [leadEq c u,leadEq a v] at h
  simp only [beforePoint,clip,pre,Net.hold,ite_eq_right ne,ite_eq_right (Ne.symm ne),
    Net.low,ite_eq_right c.1,ite_eq_right a.1] at h
  omega
end WM.Orbit
#print axioms WM.Orbit.centerFit
#print axioms WM.Orbit.leadOpen
#print axioms WM.Orbit.leadCloses
#print axioms WM.Orbit.localTone
#print axioms WM.Orbit.reachAt
#print axioms WM.Orbit.colors
#print axioms WM.Orbit.distinctTone

