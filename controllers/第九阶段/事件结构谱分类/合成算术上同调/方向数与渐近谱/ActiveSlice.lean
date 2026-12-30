import FaceOrder
namespace Spectrum.History.Counter
namespace FaceSpectrum

variable {A X Y I : Type}

/-- At most k different values. Repetitions in a witnessing list are harmless. -/
def Thin (k : Nat) (s : A → Prop) := ∃ L : List A, L.length ≤ k ∧ ∀ a, s a → a ∈ L

theorem shortCover {L M : List A} (h : L.Nodup)
    (p : ∀ x, x ∈ L → x ∈ M) : L.length ≤ M.length := by
  classical
  induction L generalizing M with
  | nil => simp
  | cons x L ih =>
    obtain ⟨w,u⟩ := List.nodup_cons.mp h
    have m := p x (List.mem_cons_self ..)
    have z := ih (M := M.erase x) u (by
      intro y g
      have neq : y ≠ x := by intro t; subst y; contradiction
      exact (List.mem_erase_of_ne neq).mpr (p y (.tail _ g)))
    rw [List.length_erase_of_mem m] at z
    cases M with
    | nil => contradiction
    | cons a M => simp at z ⊢; omega

variable {k : Nat} {S : X → Prop} {p : X → A} {f : X → Y} {x y : X}

theorem extraWord (bad : ¬Thin k (Img p S)) (L : List X) (h : L.length ≤ k) :
    ∃ w, S w ∧ p w ∉ L.map p := by
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨L.map p,by simpa using h,?_⟩
  rintro _ ⟨w,s,rfl⟩
  exact Classical.byContradiction (fun a => no ⟨w,s,a⟩)

theorem extendPair (bad : ¬Thin k (Img p S))
    (ne : p x ≠ p y) (m : Nat) (room : m+1 ≤ k) :
    ∃ L : List X, L.length = m ∧ (∀ w, w ∈ L → S w) ∧
      ((L ++ [x,y]).map p).Nodup := by
  induction m with
  | zero =>
    exact ⟨[],rfl,by simp,by simp [ne]⟩
  | succ m ih =>
    obtain ⟨L,r,s,t⟩ := ih (by omega)
    obtain ⟨z,a,b⟩ := extraWord bad (L ++ [x,y]) (by simp [r]; omega)
    refine ⟨z :: L,by simp [r],?_, List.nodup_cons.mpr ⟨b,t⟩⟩
    intro w mem
    rcases List.mem_cons.mp mem with e|e
    · exact e.symm ▸ a
    · exact s w e

/-- On a single target summand, a collision can only be on coordinates
    on which the whole slice uses at most k letters. -/
theorem activeProjection (pos : 0 < k) (bad : ¬Thin k (Img p S))
    (valid : ∀ U, (∀ z, U z → S z) → Thin k (Img f U) → Thin k (Img p U))
    (u : S x) (v : S y) (same : f x = f y) : p x = p y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨L,r,s,t⟩ := extendPair bad ne (k-1) (by omega)
  let U := fun z => z ∈ L ++ [x,y]
  have h : ∀ z, U z → S z := by
    intro z hz
    simp [U] at hz
    rcases hz with a|rfl|rfl
    · exact s z a
    · exact u
    · exact v
  have q : Thin k (Img f U) := by
    refine ⟨f y :: L.map f,by simp [r]; omega,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simp [U] at hz
    rcases hz with a|rfl|rfl
    · exact .tail _ (List.mem_map.mpr ⟨z,a,rfl⟩)
    · exact List.mem_cons.mpr (.inl same)
    · exact .head _
  obtain ⟨M,a,e⟩ := valid U h q
  have le := shortCover t (M := M) (by
    intro z hz
    obtain ⟨w,c,rfl⟩ := List.mem_map.mp hz
    exact e _ ⟨w,c,rfl⟩)
  simp [r] at le
  omega

/-- A target component with all pairs feasible cannot receive names
    from distinct source components. -/
theorem uniqueCustomer {J : Type} {K : Faces X} {L : Faces Y} {idc : X → I} {tag : Y → J}
    (h : Pull K L f) (src : ∀ U, K.ok U → ∀ x y, U x → U y → idc x = idc y)
    (dst : ∀ z w, tag z = tag w → L.ok (fun a => a = z ∨ a = w))
    (a : tag (f x) = tag (f y)) : idc x = idc y :=
  src _ (h _ (dst _ _ a)) x y (.inl rfl) (.inr rfl)

theorem projectCover {U : X → Prop} {g : Y → A}
    (rule : ∀ x, U x → p x = g (f x)) (cover : Thin k (Img f U)) :
    Thin k (Img p U) := by
  obtain ⟨L,a,b⟩ := cover
  refine ⟨L.map g,by simpa using a,?_⟩
  rintro _ ⟨z,u,rfl⟩
  exact List.mem_map.mpr ⟨f z,b _ ⟨z,u,rfl⟩,(rule z u).symm⟩

end FaceSpectrum
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.FaceSpectrum.shortCover
#print axioms Spectrum.History.Counter.FaceSpectrum.extraWord
#print axioms Spectrum.History.Counter.FaceSpectrum.extendPair
#print axioms Spectrum.History.Counter.FaceSpectrum.activeProjection
#print axioms Spectrum.History.Counter.FaceSpectrum.uniqueCustomer
#print axioms Spectrum.History.Counter.FaceSpectrum.projectCover
