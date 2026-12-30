import OrbitRim
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

variable {t : Int} {L : List I}
def Incident (N : Net I) (j : I) (L : List I) :=
  L.Nodup ∧ ∀ i, i ∈ L ↔ N.cover i j

theorem distinctOn {A C : Type} {L : List A} {f : A → C} (nd : L.Nodup)
    (inj : ∀ i ∈ L, ∀ k ∈ L, f i = f k → i=k) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,v,e⟩:=List.mem_map.mp h
      have eq:=inj b (by simp [v]) a (by simp) e
      exact nd.1 (eq ▸ v)
    exact ih nd.2 fun i v k w => inj i (by simp [v]) k (by simp [w])

theorem allUsed {A : Type} {L H : List A} (nd : L.Nodup) (sub : L ⊆ H)
    (cheap : H.length ≤ L.length) : H ⊆ L := by
  intro x h
  apply Classical.byContradiction
  intro b
  have n : (x::L).Nodup := List.nodup_cons.mpr ⟨b,nd⟩
  have u : x::L ⊆ H := fun y k => (List.mem_cons.mp k).elim (fun e => e.symm ▸ h) (fun a => sub a)
  have := n.length_le_of_subset u
  simp at this
  omega

variable (B : Board N m)
def palette (B : Board N m) (j : I) (t : Int) (L : List I) :=
  B.dir (mid N j t) j :: L.map (fun i => B.dir (pre N i j t) i)

theorem rimSize (big : spare I) (l : largeAt N j t) (c : Incident N j L)
    (src : ∃ i, N.cover i j) :
    (palette B j t L).Nodup ∧ palette B j t L ⊆ B.pins j := by
  obtain ⟨i,h⟩:=src
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro v
      obtain ⟨k,u,e⟩:=List.mem_map.mp v
      exact disjointPin B big l ((c.2 _).mp u) e
    exact distinctOn c.1 fun _ u _ v => uniquePin B l ((c.2 _).mp u) ((c.2 _).mp v)
  intro k v
  rcases List.mem_cons.mp v with a|b
  · exact a.symm ▸ firstPin B l h
  obtain ⟨u,s,e⟩:=List.mem_map.mp b
  exact e ▸ lastPin B l ((c.2 _).mp s)

theorem minimum (big : spare I) (c : Incident N j L) (src : ∃ i, N.cover i j) :
    L.length+1 ≤ (B.pins j).length := by
  obtain ⟨_,l⟩:=canPick N j
  obtain ⟨nd,m⟩:=rimSize B big l c src
  simpa [palette] using nd.length_le_of_subset m

theorem pinsOf (big : spare I) (l : largeAt N j t) (c : Incident N j L)
    (src : ∃ i, N.cover i j) (cheap : (B.pins j).length≤L.length+1) (k : Fin m) :
    k ∈ B.pins j ↔ k=B.dir (mid N j t) j ∨
    ∃ i, N.cover i j ∧ k=B.dir (pre N i j t) i := by
  obtain ⟨nd,a⟩:=rimSize B big l c src
  have b:= allUsed nd a (by simpa [palette])
  constructor
  · intro h
    rcases List.mem_cons.mp (b h) with e | v
    · exact Or.inl e
    obtain ⟨i,w,eq⟩:=List.mem_map.mp v
    exact Or.inr ⟨i,(c.2 _).mp w,eq.symm⟩
  rintro (e|⟨i,w,e⟩)
  · exact e.symm ▸ firstPin B l src.choose_spec
  exact e.symm ▸ lastPin B l w

theorem neighborOff (big : spare I) (l : largeAt N j t) (c : Incident N j L)
    (src : ∃ i, N.cover i j) (cheap : (B.pins j).length≤L.length+1)
    {k : Fin m} (a : k ∈ B.pins j) :
    ∃ u, fit N u ∧ ¬ N.ready u j ∧ B.code u=flip k (B.code (mid N j t)) := by
  rcases (pinsOf B big l c src cheap k).mp a with e|⟨i,w,e⟩
  · subst k
    exact ⟨_,stays (midFit l) (midReady _ _ _),midOff src.choose_spec _,
             B.move (midFit l) (midReady _ _ _)⟩
  subst k
  exact ⟨_,preFit l w,preOff w t,rear B l w⟩
end WM.Orbit
#print axioms WM.Orbit.distinctOn
#print axioms WM.Orbit.allUsed
#print axioms WM.Orbit.rimSize
#print axioms WM.Orbit.minimum
#print axioms WM.Orbit.pinsOf
#print axioms WM.Orbit.neighborOff

