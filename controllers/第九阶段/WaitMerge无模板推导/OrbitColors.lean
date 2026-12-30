import OrbitTone
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

variable {t u : Int}
def sharp (B : Board N m) :=
  ∀ j, ∃ L, Incident N j L ∧ (B.pins j).length≤L.length+1
def full (N : Net I) (j : I) (t : Int) := ∀ i, N.cover i j → N.d i j≤t

omit [DecidableEq I] in
theorem maximumFit (a : fit N x) (b : fit N y) :
    fit N (fun i => max (x i) (y i)) := by
  constructor
  · intro i j
    have := a.1 i j
    have := b.1 i j
    dsimp only
    omega
  intro i
  dsimp only
  have :=a.2 i
  omega

variable (B : Board N m)
theorem coexist (big : spare I) (ne : i≠j) (h : 0≤t) (k : 0≤u)
    (a : t-u<N.d j i) (b : u-t<N.d i j) : tone B i t≠tone B j u := by
  let v := fun z => max (point N i t z) (point N j u z)
  have ok : fit N v:=maximumFit (centerFit N i t) (centerFit N j u)
  have l : v i=t := by
    simp [v,point,clip,mid,Net.low,ne]
    omega
  have r : v j=u := by
    simp [v,point,clip,mid,Net.low,Ne.symm ne]
    omega
  have ia : N.ready v i := by
    intro p e
    have q:=centerReady N i h p e
    rw [centerEq N i h] at q
    rw [l]
    unfold v
    omega
  have ja : N.ready v j := by
    intro p e
    have q:=centerReady N j k p e
    rw [centerEq N j k] at q
    rw [r]
    unfold v
    omega
  have g:=fork B ok ia ja ne
  rw [localTone B big ok ia,localTone B big ok ja,l,r] at g
  exact g

theorem exactColors (big : spare I) (small : sharp B) (h : full N j t) (k : Fin m) :
    k ∈ B.pins j ↔ k=tone B j t ∨ ∃ i, N.cover i j ∧ k=tone B i (t-N.d i j) := by
  obtain ⟨L,c,b⟩:=small j
  let f := fun i => tone B i (t-N.d i j)
  let Z:=tone B j t :: L.map f
  have d : Z.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro y
      obtain ⟨i,v,e⟩:=List.mem_map.mp y
      exact (colors B big ((c.2 _).mp v) (h i ((c.2 _).mp v))).2.2 e
    apply distinctOn c.1
    intro i a u v eq
    have x:=(c.2 _).mp a
    have y:=(c.2 _).mp v
    exact distinctTone B big x y (h i x) (h u y) eq
  obtain ⟨i,s⟩:=hasInput N big j
  have a : Z ⊆ B.pins j := by
    intro w q
    rcases List.mem_cons.mp q with e|l
    · exact e.symm ▸ (colors B big s (h _ s)).2.1
    obtain ⟨x,a,e⟩:=List.mem_map.mp l
    have g:=(c.2 _).mp a
    subst w
    exact (colors B big g (h _ g)).1
  have used:=allUsed d a (by simpa [Z])
  constructor
  · intro u
    rcases List.mem_cons.mp (used u) with v|y
    · exact Or.inl v
    obtain ⟨x,a,e⟩:=List.mem_map.mp y
    exact Or.inr ⟨x,(c.2 _).mp a,e.symm⟩
  rintro (e|⟨x,u,e⟩)
  · exact e.symm ▸ (colors B big s (h _ s)).2.1
  exact e.symm ▸ (colors B big u (h _ u)).1

theorem inherits (big : spare I) (small : sharp B) (h : full N j t) (k : full N j u)
    (same : ∀ i, N.cover i j → tone B i (t-N.d i j)=tone B i (u-N.d i j)) :
    tone B j t=tone B j u := by
  have z : tone B j t∈B.pins j := (exactColors B big small h _).mpr (Or.inl rfl)
  rcases (exactColors B big small k _).mp z with e|⟨i,a,e⟩
  · exact e
  exact False.elim ((colors B big a (h i a)).2.2 ((same i a).trans e.symm))

def owner (B : Board N m) (i : I) := tone B i 0
def fixed (B : Board N m) (i : I) := ∀ t, 0≤t → tone B i t=owner B i

theorem dedicatedMove (big : spare I) (f : ∀ i, fixed B i) (u : fit N x) (r : N.ready x i) :
    B.dir x i=owner B i := (localTone B big u r).trans (f _ _ (u.2 _))

theorem dedicatedRead (big : spare I) (small : sharp B) (f : ∀ i, fixed B i)
    (j : I) (k : Fin m) :
    k ∈ B.pins j ↔ k=owner B j ∨ ∃ i, N.cover i j ∧ k=owner B i := by
  obtain ⟨t,g⟩:=canPick N j
  have nt : 0≤t := by
    have y:=g j
    simp [mid,Net.low] at y
    omega
  have h : full N j t := by
    intro i c
    have y:=g i
    simp [mid,Net.low,c.1] at y
    omega
  rw [exactColors B big small h k,f _ _ nt]
  apply or_congr Iff.rfl
  constructor <;> rintro ⟨i,s,e⟩ <;> have :=f i (t-N.d i j) (by have :=h _ s;omega) <;>
      exact ⟨i,s,by rw [e];grind⟩
end WM.Orbit
#print axioms WM.Orbit.coexist
#print axioms WM.Orbit.exactColors
#print axioms WM.Orbit.inherits
#print axioms WM.Orbit.dedicatedMove
#print axioms WM.Orbit.dedicatedRead

