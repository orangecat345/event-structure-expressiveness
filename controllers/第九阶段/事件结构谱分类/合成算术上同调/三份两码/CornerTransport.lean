import Std
namespace Spectrum.History.Counter
namespace Third

variable {X Y Z S : Type}

/-- Side agreement at every simultaneous fork. The orientation uses addition mod two. -/
theorem oddCycleImpossible {a b c r s t : Bool}
    (u : a = (r ^^ s)) (v : b = (s ^^ t)) (w : c = (r ^^ t)) :
    (a ^^ b ^^ c) = false := by
  subst a b c
  cases r <;> cases s <;> cases t <;> decide

theorem labels (p : X → Y → Bool) (q : Y → Z → Bool) (r : X → Z → Bool)
    (x₀ : X) (y₀ : Y) (z₀ : Z)
    (h : ∀ x y z, (p x y ^^ q y z) = r x z) :
    ∃ a : X → Bool, ∃ b : Y → Bool, ∃ c : Z → Bool,
      (∀ x y, (a x ^^ b y) = p x y) ∧
      (∀ y z, (b y ^^ c z) = q y z) ∧
      (∀ x z, (a x ^^ c z) = r x z) := by
  refine ⟨fun x => p x y₀ ^^ p x₀ y₀, p x₀, r x₀, ?_,?_,?_⟩
  · intro x y
    dsimp only
    have a := h x y z₀
    have b := h x₀ y z₀
    have u := h x y₀ z₀
    have v := h x₀ y₀ z₀
    revert a b u v
    generalize p x y = k
    generalize p x₀ y = l
    generalize p x y₀ = m
    generalize p x₀ y₀ = n
    generalize q y z₀ = i
    generalize q y₀ z₀ = j
    generalize r x z₀ = g
    generalize r x₀ z₀ = e
    cases k <;> cases l <;> cases m <;> cases n <;> cases i <;> cases j <;> simp <;> grind
  · intro y z
    rw [← h x₀ y z]
    cases p x₀ y <;> cases q y z <;> decide
  · intro x z
    dsimp only
    rw [← h x y₀ z, ← h x₀ y₀ z]
    cases p x y₀ <;> cases p x₀ y₀ <;> cases q y₀ z <;> decide

/-- The two arms need not have the same supporting code before the move.
    A common one, if it exists, must land on one and the same side. -/
def Arms (R : X → Y → Z → S → Prop) (x : X) (J : Y → Prop) (K : Z → Prop)
    (y : Y) (z : Z) (u : S) :=
  (∀ j, J j → R x j z u) ∧ (∀ k, K k → R x y k u)

theorem armSide (R : X → Y → Z → S → Prop) (x v : X) (J : Y → Prop) (K : Z → Prop)
    (y : Y) (z : Z) (u : S) (hy : J y) (_hz : K z)
    (cover : Arms R x J K y z u) (f : Bool → Y → Z → S)
    (move : ∃ w, ∀ j k, R x j k u → R v j k w)
    (two : ∀ j k w, R v j k w → ∃ b, f b j k = w)
    (rows : ∀ b c j k l, f b j k = f c j l → b = c)
    (cols : ∀ b c j k l, f b j k = f c l k → b = c) :
    ∃ b w, (∀ j, J j → f b j z = w) ∧ (∀ k, K k → f b y k = w) := by
  obtain ⟨w,hw⟩ := move
  obtain ⟨b,hb⟩ := two y z w (hw y z (cover.1 y hy))
  refine ⟨b,w,?_,?_⟩
  · intro j h
    obtain ⟨c,hc⟩ := two j z w (hw j z (cover.1 j h))
    rw [cols b c y z j (hb.trans hc.symm)]
    exact hc
  · intro k h
    obtain ⟨c,hc⟩ := two y k w (hw y k (cover.2 k h))
    rw [rows b c y z k (hb.trans hc.symm)]
    exact hc

/-- At a pivot the two maximal faces intersect. If they were transported to
    the same side of another fork, one uniform code would cover their union. -/
theorem intersectSide (F G : X → Prop) (x : X) (hx : F x) (gx : G x)
    (f : Bool → X → S)
    (incomp : ∀ b u, (∀ a, F a → f b a = u) → (∀ a, G a → f b a = u) → False)
    {b c : Bool} {u v : S}
    (a : ∀ i, F i → f b i = u) (d : ∀ i, G i → f c i = v) : b ≠ c := by
  intro h
  subst c
  have hh : u = v := (a x hx).symm.trans (d x gx)
  subst v
  exact incomp b u a d

/-- If both witnesses at a fixed point are in a subrelation, any other
    original witness there is in the subrelation as well. -/
theorem fillTwo (P Q : S → Prop) (u v : S) (neq : u ≠ v)
    (hu : Q u) (hv : Q v) (sub : ∀ w, Q w → P w)
    (wd : ∀ a b c, P a → P b → P c → a = b ∨ a = c ∨ b = c) :
    ∀ w, P w → Q w := by
  intro w hw
  rcases wd u v w (sub u hu) (sub v hv) hw with h | h | h
  · exact False.elim (neq h)
  · exact h ▸ hu
  · exact h ▸ hv

/-- Coarsen the nonmaximal P classes to their containing Q classes. -/
def coarse {A B : Type} (P : X → A) (Q : X → B) (big : A → Bool) (x : X) : Sum A B :=
  if big (P x) then .inl (P x) else .inr (Q x)

theorem coarseKeeps {A B : Type} (P : X → A) (Q : X → B) (big : A → Bool)
    (nested : ∀ x y, P x = P y → big (P x) = false → Q x = Q y)
    {x y : X} (e : P x = P y) : coarse P Q big x = coarse P Q big y := by
  unfold coarse
  cases h : big (P x) <;> simp [← e, h, nested x y e]

theorem coarseMove {A B : Type} (P : X → A) (Q : X → B) (big : A → Bool)
    (nested : ∀ x y, P x = P y → big (P x) = false → Q x = Q y)
    (move : X → X → Prop)
    (p : ∀ x y u v, P x = P y → move x u → move y v → P u = P v)
    (q : ∀ x y u v, Q x = Q y → move x u → move y v → Q u = Q v)
    (safe : ∀ x u, big (P x) = false → move x u → ∀ v, Q u = Q v → P u = P v)
    {x y u v : X} (e : coarse P Q big x = coarse P Q big y)
    (a : move x u) (b : move y v) : coarse P Q big u = coarse P Q big v := by
  apply coarseKeeps P Q big nested
  cases hx : big (P x) <;> cases hy : big (P y) <;> simp [coarse,hx,hy] at e
  · exact safe x u hx a v (q x y u v e a b)
  · exact p x y u v e a b

end Third
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Third.oddCycleImpossible
#print axioms Spectrum.History.Counter.Third.labels
#print axioms Spectrum.History.Counter.Third.armSide
#print axioms Spectrum.History.Counter.Third.intersectSide
#print axioms Spectrum.History.Counter.Third.fillTwo
#print axioms Spectrum.History.Counter.Third.coarseKeeps
#print axioms Spectrum.History.Counter.Third.coarseMove
