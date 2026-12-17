import Std
namespace RecordGrowth

variable {K : Type} [DecidableEq K]

-- The sets E, D and U are represented by lists.
-- U contains every reachable code outside E and D.
-- a, b are the two blind updates, not guard queries.
def aux (D : List K) (a b : K → K) (u : K) :=
  if b u ∈ D then b (a u) else b u

theorem two_images (E D U : List K) (a b : K → K)
    (dis : ∀ d ∈ D, ∀ e ∈ E, a d ≠ b e)
    (apart : ∀ d ∈ D, a d ∉ D)
    (x : K) (hx : x ∈ D ∨ x ∈ U) (hz : b x ∈ D ∨ b x ∈ U)
    (hy : a x ∈ E ∨ a x ∈ D ∨ a x ∈ U)
    (comm : a (b x) = b (a x)) :
    a (b x) ∈ U.map a ++ U.map (aux D a b) := by
  rw [List.mem_append]
  rcases hz with bz|bz
  · right
    rcases hy with ey|dy|uy
    · exact False.elim (dis (b x) bz (a x) ey comm)
    · rcases hx with dx|ux
      · exact False.elim (apart x dx dy)
      · exact List.mem_map.mpr ⟨x,ux,by simp [aux,bz,comm]⟩
    · have notD : b (a x) ∉ D := by
        rw [← comm]
        exact apart (b x) bz
      exact List.mem_map.mpr ⟨a x,uy,by simp [aux,notD,comm]⟩
  · exact .inl (List.mem_map.mpr ⟨b x,bz,rfl⟩)

private theorem size_le (P Q : List K) (nd : P.Nodup) (sub : P ⊆ Q) :
    P.length ≤ Q.length := by
  induction P generalizing Q with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,nl⟩ := List.nodup_cons.mp nd
    have xq : x ∈ Q := sub (by simp)
    have h : l ⊆ Q.erase x := by
      intro z hz
      apply (List.mem_erase_of_ne (show z ≠ x from fun e => ne (e ▸ hz))).mpr
      exact sub (by simp [hz])
    have t := ih _ nl h
    rw [List.length_erase_of_mem xq] at t
    have pos : 0 < Q.length := by cases Q <;> simp_all
    simp only [List.length_cons]
    omega

theorem amplification (E D U F : List K) (a b : K → K) (m : Nat)
    (dis : ∀ d ∈ D, ∀ e ∈ E, a d ≠ b e)
    (apart : ∀ d ∈ D, a d ∉ D)
    (nd : F.Nodup)
    (paths : ∀ f ∈ F, ∃ x, (x ∈ D ∨ x ∈ U) ∧ (b x ∈ D ∨ b x ∈ U) ∧
      (a x ∈ E ∨ a x ∈ D ∨ a x ∈ U) ∧ a (b x) = b (a x) ∧ f = a (b x))
    (hE : m ≤ E.length) (hD : m ≤ D.length) (hF : m ≤ F.length) :
    5 * m ≤ 2 * (E.length + D.length + U.length) := by
  have sub : F ⊆ U.map a ++ U.map (aux D a b) := by
    intro f hf
    obtain ⟨x,hx,hz,hy,comm,rfl⟩ := paths f hf
    exact two_images E D U a b dis apart x hx hz hy comm
  have h := size_le _ _ nd sub
  simp only [List.length_append,List.length_map] at h
  omega

#print axioms two_images
#print axioms amplification
end RecordGrowth
