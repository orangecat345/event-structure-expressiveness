import OrbitMotion
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

def mid (N : Net I) (j : I) (t : Int) : Counts I := fun k => N.low j k+t
def pre (N : Net I) (i j : I) (t : Int) : Counts I := fun k => N.hold i j k+t
def highAt (N : Net I) (j : I) (t : Int) : Counts I := fun k => N.high j k+t
def largeAt (N : Net I) (j : I) (t : Int) := ∀ k, 1≤mid N j t k

omit [DecidableEq I] in
theorem shiftFits (v : N.valid x) (t : Int) : N.valid (fun i => x i+t) := by
  intro i j
  have :=v i j
  dsimp only
  omega

omit [DecidableEq I] in
theorem shiftOK (x : Counts I) (t : Int) : N.ready (fun i => x i+t) j ↔ N.ready x j := by
  have sub (i : I) : x j+t-(x i+t)=x j-x i := by omega
  simp [Net.ready,sub]

variable {t : Int}
theorem canPick (N : Net I) (j : I) : ∃ t, largeAt N j t := by
  obtain ⟨a,v⟩:=N.offset (N.low j)
  exact ⟨a+1,fun i => by unfold mid;have := v i;omega⟩

theorem later (l : largeAt N j t) : largeAt N j (t+1) := by
  intro i
  have := l i
  unfold mid at *
  omega

theorem midFit (l : largeAt N j t) : fit N (mid N j t) :=
  ⟨shiftFits (N.low_valid j) _,fun i => Int.le_trans (by decide) (l i)⟩

theorem midReady (N : Net I) (j : I) (t : Int) : N.ready (mid N j t) j :=
  (shiftOK _ _).mpr (N.low_ready j)

theorem midOff (c : N.cover i j) (t : Int) :
    ¬N.ready (step (mid N j t) j) j := by
  intro r
  have s:= r i c.1
  simp [step,mid,Net.low,c.1] at s
  omega

theorem preFit (l : largeAt N j t) (c : N.cover i j) : fit N (pre N i j t) := by
  refine ⟨shiftFits (N.hold_valid c) _,?_⟩
  intro k
  have := l k
  unfold mid at this
  unfold pre Net.hold
  split <;> omega

theorem preReady (c : N.cover i j) (t : Int) : N.ready (pre N i j t) i :=
  (shiftOK _ _).mpr (N.unlock c).1

theorem preOff (c : N.cover i j) (t : Int) : ¬N.ready (pre N i j t) j :=
  fun h => N.hold_off c ((shiftOK _ _).mp h)

theorem enter (N : Net I) (i j : I) (t : Int) :
    step (pre N i j t) i = mid N j t := by
  funext k
  by_cases e : k=i <;> simp [step,pre,Net.hold,mid,e] <;> omega

variable (B : Board N m)

theorem onPin {c : Fin m} (u : fit N x) (v : fit N y)
    (a : N.ready x j) (b : ¬N.ready y j) (e : B.code y=flip c (B.code x)) :
    c ∈ B.pins j := by
  apply Classical.byContradiction
  intro no
  apply b
  apply (B.gate u v j _).mp a
  intro i h
  have ne : i≠c := fun f => no (f ▸ h)
  rw [e,away ne]

theorem firstPin (l : largeAt N j t) (c : N.cover i j) :
    B.dir (mid N j t) j ∈ B.pins j :=
  onPin B (midFit l) (stays (midFit l) (midReady _ _ _)) (midReady _ _ _)
    (midOff c _) (B.move (midFit l) (midReady _ _ _))

theorem rear (l : largeAt N j t) (c : N.cover i j) :
    B.code (pre N i j t)=flip (B.dir (pre N i j t) i) (B.code (mid N j t)) := by
  have a:=B.move (preFit l c) (preReady c _)
  rw [enter] at a
  rw [a,twice]

theorem lastPin (l : largeAt N j t) (c : N.cover i j) :
    B.dir (pre N i j t) i ∈ B.pins j :=
  onPin B (midFit l) (preFit l c) (midReady _ _ _) (preOff c _) (rear B l c)

theorem disjointPin (big : spare I) (l : largeAt N j t) (c : N.cover i j) :
    B.dir (pre N i j t) i ≠ B.dir (mid N j t) j := by
  intro eq
  have r : N.ready (step (pre N i j t) i) j := by rw [enter];exact midReady _ _ _
  have bad:=noncancel B big (preFit l c) (preReady c t) r
  rw [enter,B.move (midFit l) (midReady _ _ _)] at bad
  exact bad (by rw [rear B l c,eq])

theorem uniquePin (l : largeAt N j t) {k : I} (c : N.cover i j) (d : N.cover k j)
    (eq : B.dir (pre N i j t) i = B.dir (pre N k j t) k) : i=k := by
  apply Classical.byContradiction
  intro ne
  have e : B.code (pre N i j t)=B.code (pre N k j t) := by
    rw [rear B l c,rear B l d,eq]
  have h:=distinguish B (preFit l c) (preFit l d) e i k
  simp [pre,Net.hold,ne,Ne.symm ne] at h
  omega
end WM.Orbit
#print axioms WM.Orbit.canPick
#print axioms WM.Orbit.midOff
#print axioms WM.Orbit.enter
#print axioms WM.Orbit.onPin
#print axioms WM.Orbit.firstPin
#print axioms WM.Orbit.lastPin
#print axioms WM.Orbit.disjointPin
#print axioms WM.Orbit.uniquePin

