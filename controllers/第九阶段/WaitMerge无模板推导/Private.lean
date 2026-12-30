import Semantics
namespace WM.Machine
variable {I Q : Type} [DecidableEq I] {e : I → Bool}
variable (m : Machine e Q) (l : List I) (covers : ∀ i, i ∈ l)
include covers

theorem anyFree (s : I → Bool) : ∃ x, m.live (free s) x := by
  obtain ⟨x,h,_⟩ := m.fill (dst:=s) m.init (by simp [empty,free]) (by simp [Valid,empty,free])
    (fun _ => True) trivial (by simp) l (fun i _ _ => covers i)
  exact ⟨x,h⟩

theorem anyWait (s : I → Bool) (early : ∀ i, s i = true → e i = true) :
    ∃ x, m.live ⟨s,true⟩ x := by
  obtain ⟨x,h⟩ := anyFree m l covers (fun _ => true)
  have hw : m.live wait0 (m.update x .post) := m.move (a:=.post) h (by simp [Enabled,free])
  obtain ⟨y,hy,_⟩ := m.fill (dst:=s) hw (by simp [wait0]) (fun i _ => early i)
    (fun _ => True) trivial (by simp) l (fun i _ _ => covers i)
  exact ⟨y,hy⟩

/-- After fixing any one privately written bit, a single half of the code
    space contains all free configurations and at least one occupied configuration.
    No commutation, fixed representation, or one-flip hypothesis is used. -/
theorem fixedSlice (bit : Q → Bool) (owner : Act I)
    (stay : ∀ s x a, m.live s x → Enabled e s a → a ≠ owner → bit (m.update x a) = bit x) :
    ∃ v, (∀ s, ∃ x, m.live (free s) x ∧ bit x=v) ∧ ∃ y, m.live wait0 y ∧ bit y=v := by
  have advance : ∀ (s t : I → Bool) (x : Q), m.live (free s) x →
      (∀ i, s i=true → t i=true) →
      (∀ i, s i=false → t i=true → Act.input i ≠ owner) →
      ∃ y, m.live (free t) y ∧ bit y=bit x := by
    intro s t x h sub avoid
    refine m.fill (dst:=t) h sub (by simp [Valid,free]) (fun y => bit y=bit x) rfl ?_ l
      (fun i _ _ => covers i)
    intro i hi ti u z hz enabled eq
    exact (stay _ _ _ hz enabled (avoid i hi ti)).trans eq
  have post : ∀ x, m.live full x → m.live wait0 (m.update x .post) :=
    fun _ h => m.move (a:=.post) h (by simp [Enabled,full,free])
  have back : ∀ x, m.live wait0 x → m.live empty (m.update x .back) :=
    fun _ h => m.move (a:=.back) h rfl
  cases howner : owner with
  | back =>
    have start : ∀ s, ∃ y, m.live (free s) y ∧ bit y = bit m.root :=
      fun s => advance _ s m.root m.init (by simp) (by simp [howner])
    obtain ⟨x,h,eq⟩ := start (fun _ => true)
    exact ⟨_,start,_,post x h,(stay _ _ .post h (by simp [Enabled,free]) (by simp [howner])).trans eq⟩
  | post =>
    obtain ⟨x,h⟩ := anyFree m l covers (fun _ => true)
    have p := post x h
    have b := back _ p
    refine ⟨_,?_,_,p,rfl⟩
    intro s
    obtain ⟨y,r,u⟩ := advance _ s _ b (by simp) (by simp [howner])
    exact ⟨y,r,u.trans (stay _ _ .back p rfl (by simp [howner]))⟩
  | input i =>
    have a : Enabled e empty (.input i) := by simp [Enabled,empty,free]
    have h := m.move m.init a
    have above : ∀ s, s i=true →
        ∃ y, m.live (free s) y ∧ bit y = bit (m.update m.root (.input i)) := by
      intro s hs
      refine advance (put (fun _ => false) i) s _ h ?_ ?_
      · intro j hj
        have ji : j=i := by simpa [put] using hj
        exact ji.symm ▸ hs
      · simp [put,howner]; exact fun _ hne _ => hne
    obtain ⟨x,hx,eq⟩ := above (fun _ => true) rfl
    have p := post x hx
    have ep := (stay _ _ .post hx (by simp [Enabled,free]) (by simp [howner])).trans eq
    have b := back _ p
    have eb := (stay _ _ .back p rfl (by simp [howner])).trans ep
    refine ⟨_,?_,_,p,ep⟩
    intro s
    cases u : s i with
    | true => exact above s u
    | false =>
      obtain ⟨y,r,k⟩ := advance _ s _ b (by simp) (by
        intro j _ v; rw [howner]; intro c; cases c; simp [u] at v)
      exact ⟨_,r,k.trans eb⟩
end WM.Machine
#print axioms WM.Machine.anyWait
#print axioms WM.Machine.fixedSlice

