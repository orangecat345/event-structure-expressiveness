import OrbitFork
import FullFan
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Returns
namespace Fan
variable {J K : Type} [DecidableEq J] [DecidableEq K] {m : Nat}
    {D : K → J → Bool} {l : List (Ev J K)} {al : ∀ a, a∈l}
variable (B : Board (graph D l al) m) (big : spare (Ev J K)) (small : sharp B)
    (two : ∃ x y : K, x≠y)

omit [DecidableEq J] [DecidableEq K] in
theorem enough (i : J) (b : K) : spare (Ev J K) := by
  intro x y
  by_cases a : Ev.post=x ∨ Ev.post=y
  · by_cases c : Ev.input i=x ∨ Ev.input i=y
    · exact ⟨.back b,by grind⟩
    exact ⟨.input i,by grind⟩
  exact ⟨.post,by grind⟩

theorem backOnly (b : K) : only (graph D l al) .post (.back b) :=
  ⟨(back D l al b _).mpr rfl,fun i => (back D l al b i).mp⟩

include big small two
theorem fixedPost : fixed B .post := by
  obtain ⟨x,y,v⟩:=two
  exact twoChildren B big small (x:=.back x) (y:=.back y)
    (by simpa) (backOnly x) (backOnly y)

theorem fixedBack (b : K) : fixed B (.back b) := by
  apply passOn B big small
  · intro i c
    rw [(back D l al b i).mp c]
    exact fixedPost B big small two
  intro i c
  rw [(back D l al b i).mp c]
  simp [graph,dist]

theorem prior (i : J) (a : Ev J K) (k : (graph D l al).cover a (.input i)) : fixed B a := by
  rcases (input D l al i a).mp k with ⟨rfl,_⟩|⟨b,rfl,_⟩
  · exact fixedPost B big small two
  exact fixedBack B big small two b

omit small two in
theorem inputPost (i : J) {t : Int} (h : 0≤t) :
    tone B (.input i) t ∈ B.pins .post ∧
      tone B (.input i) t ≠ tone B .post t := by
  have x : (graph D l al).cover (.input i) .post :=
    (postAll D l al _).mpr (Or.inl ⟨i,rfl⟩)
  have u : (graph D l al).d (.input i) .post≤t := h
  have q:=colors B big x u
  simpa [graph,dist] using And.intro q.1 q.2.2

theorem differs (i : J) (b : K) (t : Int) (v : 1≤t) :
    tone B (.input i) t ≠ owner B (.back b) := by
  have f := fixedBack B big small two b (t-1) (by omega)
  rw [←f]
  by_cases q : D b i = true
  · have a : (graph D l al).cover (.back b) (.input i) :=
      (input D l al _ _).mpr (Or.inr ⟨b,rfl,q⟩)
    have h : (graph D l al).d (.back b) (.input i)≤t := by simp [graph,dist,q,v]
    have e:=(colors B big a h).2.2
    exact Ne.symm (by simpa [graph,dist,q] using e)
  exact coexist B big (by simp) (by omega) (by omega)
    (by simp [graph,dist,q];omega) (by simp [graph,dist];omega)

theorem blockedNotPost (b : K) (i : J) (p : D b i=true) :
    owner B (.back b) ∉ B.pins .post := by
  intro w
  have a : full (graph D l al) .post 1 := by
    intro u _
    cases u <;> simp [graph,dist]
  rcases (exactColors B big small a _).mp w with r|⟨z,u,g⟩
  · have c : (graph D l al).cover .post (.back b) := (backOnly b).1
    have h := (colors B big c (t:=0) (by simp [graph,dist])).2.2
    rw [fixedPost B big small two 1 (by decide)] at r
    apply h
    simpa [owner,graph,dist] using r.symm
  rcases (postAll D l al _).mp u with ⟨a,rfl⟩|⟨k,rfl,e⟩
  · apply differs B big small two a b 1 (by decide)
    simpa [graph,dist] using g.symm
  have ne : b≠k := by rintro rfl;have :=e i;grind
  have bad:=coexist B big (i:=.back b) (j:=.back k) (t:=0) (u:=0)
    (by simp [ne]) (by decide) (by decide) (by simp [graph,dist,Ne.symm ne]) (by simp [graph,dist,ne])
  exact bad (by simpa [owner,graph,dist] using g)

theorem fixedInput (i : J) : fixed B (.input i) := by
  apply atStart B big small (prior B big small two i) 1
  · intro a v
    rcases (input D l al i a).mp v with ⟨rfl,_⟩|⟨b,rfl,d⟩ <;> simp [graph,dist, *]
  intro t u a q
  obtain ⟨inP,no⟩:=inputPost B big i u
  rcases (input D l al i a).mp q with ⟨rfl,_⟩|⟨b,rfl,e⟩
  · rw [←fixedPost B big small two t u]
    exact no
  intro eq
  exact blockedNotPost B big small two b i e (eq ▸ inP)

theorem every (a : Ev J K) : fixed B a := by
  cases a with
  | input i => exact fixedInput B big small two i
  | post => exact fixedPost B big small two
  | back b => exact fixedBack B big small two b
end Fan
end WM.Orbit
#print axioms WM.Orbit.Fan.enough
#print axioms WM.Orbit.Fan.fixedPost
#print axioms WM.Orbit.Fan.fixedBack
#print axioms WM.Orbit.Fan.differs
#print axioms WM.Orbit.Fan.blockedNotPost
#print axioms WM.Orbit.Fan.fixedInput
#print axioms WM.Orbit.Fan.every

