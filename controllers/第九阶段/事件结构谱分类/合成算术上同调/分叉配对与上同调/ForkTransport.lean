import ForkSection
namespace Spectrum.History.Counter

namespace Fork
variable {Q : Type} {R S : Cube Q}

def shift (a b : Bool) (x : P) := x.map (fun s => (s ^^ a) ^^ b)

/-- Every history carrying the same code must use the same successor.
    The other mode is reset to a star; the retained axis changes sign convention. -/
def Moves (R S : Cube Q) (a b : Bool) :=
  ∀ q, ∃ p, ∀ x y z, R x y z q → S (shift a b x) none z p

theorem move_sign (a b x : Bool) : shift a b (x ^^ a) = some (x ^^ b) := by
  cases a <;> cases b <;> cases x <;> rfl

theorem move_thick {a b} (m : Moves R S a b) {r x} (h : Thick R r (x ^^ a)) :
    Thick S r (x ^^ b) := by
  obtain ⟨q,z,u,v,w⟩ := h
  obtain ⟨p,f⟩ := m q
  have g := f _ _ _ w
  rw [move_sign] at g
  exact ⟨p,z,f _ _ _ u,f _ _ _ v,g⟩

theorem move_lower {a b} (m : Moves R S a b) {r x} (h : Lower R r (x ^^ a)) :
    Lower S r (x ^^ b) := by
  obtain ⟨q,u,v,w⟩ := h
  obtain ⟨p,f⟩ := m q
  have c := f _ _ _ w
  have d := f _ _ _ u
  rw [move_sign] at c d
  exact ⟨p,d,f _ _ _ v,c⟩

theorem move_mark {a b} (m : Moves R S a b) (n : Moves S R b a)
    {r x} (h : Mark R r (x ^^ a)) : Mark S r (x ^^ b) := by
  rcases h with h|⟨i,h⟩
  · exact Or.inl (move_thick m h)
  refine Or.inr ⟨?_,move_lower m h⟩
  rintro ⟨y,g⟩
  exact i ⟨_, move_thick (x := y ^^ b) n (by simpa using g)⟩

theorem move_sound {a b X} (m : Moves R S a b) (n : Moves S R b a)
    (p : Sound R X a) : Sound S X b :=
  ⟨fun r s => (p.1 r s).trans ⟨move_thick m,move_thick n⟩,
   fun r s => (p.2 r s).trans ⟨move_mark m n,move_mark n m⟩⟩

/-- All hypotheses refer to cuts and common updates, not to a chosen controller template. -/
theorem cut_rectangle {I J : Type} (i₀ : I) (j₀ : J) (D : I → J → Bool)
    (T : I → J → Cube Q) (L : I → J → List Q)
    (H : ∀ i j, Local (T i j)) (A : ∀ i j, Stock (T i j) (L i j))
    (rows : ∀ i j k, Moves (T i j) (T i k) false false)
    (cols : ∀ i j h, Moves (rev (T i j)) (rev (T h j)) (D i j) (D h j)) :
    Zone D (fun i j => (L i j).length) (fun i j => Good (T i j)) := by
  let X : I → Side := fun i => Classical.choose (side_exists (H i j₀) false)
  let Y : J → Side := fun j => Classical.choose (side_exists (flip (H i₀ j)) (D i₀ j))
  apply rectangle (X := X) (Y := Y)
  intro i j
  apply tile_of_cube (H i j) (A i j)
  · exact move_sound (rows i j₀ j) (rows i j j₀)
       (Classical.choose_spec (side_exists (H i j₀) false))
  · exact move_sound (cols i₀ j i) (cols i j i₀)
       (Classical.choose_spec (side_exists (flip (H i₀ j)) (D i₀ j)))

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.move_sign
#print axioms Spectrum.History.Counter.Fork.move_thick
#print axioms Spectrum.History.Counter.Fork.move_lower
#print axioms Spectrum.History.Counter.Fork.move_mark
#print axioms Spectrum.History.Counter.Fork.move_sound
#print axioms Spectrum.History.Counter.Fork.cut_rectangle
