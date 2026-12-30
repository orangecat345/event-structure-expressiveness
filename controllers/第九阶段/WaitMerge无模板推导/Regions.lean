import Reach
namespace WM
variable {I : Type} [DecidableEq I] {e : I → Bool}

/-- Integer differences are constant for each action, including disabled
    contexts only through the marked vertices of actual edges. -/
structure Region (e : I → Bool) where
  val : State I → Int
  delta : Act I → Int
  zero : val empty=0
  bit : ∀ s, Valid e s → val s=0 ∨ val s=1
  step : ∀ s a, Valid e s → Enabled e s a → val (next s a)=val s + delta a

namespace Region
variable (r : Region e)

theorem distribute (g : I → Bool) (h : Valid e ⟨g,true⟩) :
    r.val ⟨g,true⟩ = r.val (free g) + r.val wait0 := by
  have k : r.val (free g)=r.val ⟨g,true⟩ + r.delta .back := r.step _ .back h rfl
  have k0 : r.val empty=r.val wait0 + r.delta .back :=
    r.step wait0 .back (by simp [Valid,wait0]) rfl
  have init:=r.zero
  omega

theorem positive (i : I) (hi : r.delta (.input i) ≠ 0) :
    r.delta (.input i) = 1 := by
  have k := r.step empty (.input i) (by simp [Valid,empty,free]) (by simp [Enabled,empty,free])
  have b := r.bit (next empty (.input i)) (by simp [Valid,next,empty,free])
  have init:=r.zero
  omega

theorem forced (i : I) (hi : r.delta (.input i) ≠ 0) (g : I → Bool) :
    r.val (free g) = (g i).toNat := by
  have d := r.positive i hi
  have b := r.bit (free g) (by simp [Valid,free])
  cases gi : g i with
  | false =>
    have k := r.step (free g) (.input i) (by simp [Valid,free]) (by simp [Enabled,free,gi])
    have t := r.bit (next (free g) (.input i)) (by simp [Valid,next,free])
    simp only [Bool.toNat_false] <;> omega
  | true =>
    let u : I → Bool := fun j => if j=i then false else g j
    have k := r.step (free u) (.input i) (by simp [Valid,free]) (by simp [Enabled,free,u])
    have eq : put u i = g := by
      funext j
      by_cases ji : j=i <;> simp [put,u,ji,gi]
    have t := r.bit (free u) (by simp [Valid,free])
    change r.val (free (put u i))=_ at k
    rw [eq] at k
    simp only [Bool.toNat_true] <;> omega

theorem unique (i j : I) (hi : r.delta (.input i) ≠ 0) (hj : r.delta (.input j) ≠ 0) :
    i=j := by
  apply Classical.byContradiction
  intro ne
  have eq := (r.forced i hi (fun l => decide (l=i))).symm.trans (r.forced j hj _)
  simp [Ne.symm ne] at eq

theorem noInput (l : List I) (covers : ∀ i, i∈l)
    (none : ∀ i, r.delta (.input i)=0) (g : I → Bool) : r.val (free g)=0 := by
  let m := counterMachine e
  have keep : ∀ i, ∀ u y, m.live u y → Enabled e u (.input i) →
      r.val y=0 → r.val (m.update y (.input i))=0 := by
    intro i u y h k v
    have ey : u=y := h.2
    subst y
    exact (r.step _ _ h.1 k).trans (by simp [none,v])
  obtain ⟨y,hy,hv⟩ := m.fill (dst:=g) m.init (by simp [empty,free]) (by simp [Valid,empty,free])
    (fun x => r.val x=0) r.zero (fun i _ _ => keep i) l (fun i _ _ => covers i)
  have eq : free g=y := hy.2
  rw [eq]; exact hv

/-- Complete list: zero, occupancy, one pending input, or a late pending
    input plus occupancy. This is about integer regions, not all Boolean codes. -/
theorem classification (l : List I) (covers : ∀ i, i∈l) :
    (∃ z : Bool, ∀ s, Valid e s → r.val s = (s.busy && z).toNat) ∨
    (∃ i z, (z=true → e i=false) ∧ ∀ s, Valid e s →
      r.val s = (s.got i).toNat + ((s.busy && z).toNat : Int)) := by
  have hz : ∃ z : Bool, r.val wait0 = z.toNat := by
    rcases r.bit wait0 (by simp [Valid,wait0]) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨z,hz⟩ := hz
  by_cases act : ∃ i, r.delta (.input i)≠0
  · obtain ⟨i,hi⟩ := act
    right
    refine ⟨i,z,?_,?_⟩
    · intro h
      subst z
      cases v : e i with
      | false => rfl
      | true =>
        have ok : Valid e ⟨e,true⟩ := fun _ _ x => x
        have k := r.distribute e ok
        rw [r.forced i hi,v,hz] at k
        have b := r.bit ⟨e,true⟩ ok
        simp at k
        omega
    · rintro ⟨g,_|_⟩ ok
      · simpa [free] using r.forced i hi g
      · rw [r.distribute g ok,r.forced i hi,hz]; simp
  · left
    have none : ∀ i, r.delta (.input i)=0 := by simpa using act
    refine ⟨z,?_⟩
    rintro ⟨g,_|_⟩ ok
    · simpa [free] using r.noInput l covers none g
    · rw [r.distribute g ok,r.noInput l covers none,hz]; simp

end Region
end WM
#print axioms WM.Region.unique
#print axioms WM.Region.classification

