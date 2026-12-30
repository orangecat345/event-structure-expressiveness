import OrbitPalette
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

variable {t : Int} {L : List I}
theorem increase (h : N.Walk x y) (k : I) : x k≤y k := by
  induction h with
  | refl => exact Int.le_refl _
  | @add u v i _ _ ih => by_cases e : k=i <;> simp [step,e] at * <;> omega

theorem midToHigh (N : Net I) (j : I) (t : Int) :
    ∀ k, mid N j t k ≤ highAt N j t k := by
  intro k
  by_cases k0 : k=j
  · subst k
    simp [mid,highAt,Net.low,Net.high,N.zero]
    omega
  have h:=N.live k j k0
  simp only [highAt,mid,Net.high,Net.low,ite_eq_right k0]
  omega

variable (B : Board N m)
def sameView (B : Board N m) (j : I) (x y : Counts I) :=
  ∀ k ∈ B.pins j, B.code x k=B.code y k

theorem avoidPins (big : spare I) (l : largeAt N j t) (c : Incident N j L)
    (src : ∃ i, N.cover i j) (cheap : (B.pins j).length≤L.length+1)
    (u : fit N x) (a : sameView B j (mid N j t) x)
    (s : N.ready x i) (r : N.ready x j) (ne : j≠i) : B.dir x i ∉ B.pins j := by
  intro h
  obtain ⟨w,b,no,e⟩:=neighborOff B big l c src cheap h
  apply no
  apply (B.gate (stays u s) b j _).mp (steady r ne)
  intro k v
  rw [B.move u s,e]
  simp [Cube.flip,a k v]

theorem frozenPath (big : spare I) (l : largeAt N j t) (c : Incident N j L)
    (src : ∃ i, N.cover i j) (cheap : (B.pins j).length≤L.length+1)
    (h : N.Walk x y) (u : fit N x) (r : N.ready x j) (hold : x j=y j)
    (f : sameView B j (mid N j t) x) (g : x i<y i) :
    ∃ z, fit N z ∧ N.ready z i ∧ z i=x i ∧ B.dir z i ∉ B.pins j := by
  induction h with
  | refl => omega
  | @add x y k s w ih =>
    have ne : j≠k := by
      have q:=increase w j
      intro e
      simp [step,e] at q hold
      omega
    have d:=avoidPins B big l c src cheap u f s r ne
    by_cases b : i=k
    · subst k
      exact ⟨x,u,s,rfl,d⟩
    have v : sameView B j (mid N j t) (step x k) := by
      intro a b
      have e : a≠B.dir x k := fun g => d (g ▸ b)
      rw [B.move u s,away e,f a b]
    obtain ⟨z,a,k',e,d'⟩:=ih (stays u s) (steady r ne)
      (by simpa [step,ne]) v (by simpa [step,b])
    exact ⟨z,a,k',by simpa [step,b] using e,d'⟩

theorem mustBeUnit (big : spare I) (c : Incident N j L)
    (cheap : (B.pins j).length≤L.length+1) : N.one j := by
  intro i ij
  have pos:=N.live i j ij.1
  apply Classical.byContradiction
  intro wide
  obtain ⟨t,l⟩:=canPick N j
  have a:=midFit l
  have w:=N.more a.1 (shiftFits (N.high_valid j) t) (midToHigh N j t)
  have along : mid N j t j=highAt N j t j := by
    simp [mid,highAt,Net.high,Net.low,N.zero]
    omega
  have g : mid N j t i<highAt N j t i := by
    simp only [mid,highAt,Net.high,Net.low,ite_eq_right ij.1]
    omega
  obtain ⟨z,u,r,e,b⟩:=frozenPath B big l c ⟨i,ij⟩ cheap w a
    (midReady _ _ _) along (fun _ _ => rfl) g
  have n:=later l
  have eq : z i=pre N i j (t+1) i := by
    rw [e]
    simp [pre,mid,Net.hold]
    omega
  rw [byCount B big u (preFit n ij) r (preReady ij _) eq] at b
  exact b (lastPin B n ij)

theorem perAction (big : spare I) (c : Incident N j L) (src : ∃ i, N.cover i j) :
    L.length+1+(if N.one j then 0 else 1) ≤ (B.pins j).length := by
  have a:=minimum B big c src
  split
  · omega
  next h =>
    have b : ¬ (B.pins j).length≤L.length+1 := fun k => h (mustBeUnit B big c k)
    omega
end WM.Orbit
#print axioms WM.Orbit.avoidPins
#print axioms WM.Orbit.frozenPath
#print axioms WM.Orbit.mustBeUnit
#print axioms WM.Orbit.perAction

