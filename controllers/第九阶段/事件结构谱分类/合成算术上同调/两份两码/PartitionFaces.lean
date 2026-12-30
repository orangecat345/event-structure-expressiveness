import Std
namespace Spectrum.History.Counter

namespace TwoPrices

variable {X Y Q A B : Type}

/-- The only residual block is contained in an additional face. -/
def merge (P : X → Q) (leave : Q → Bool) (x : X) : Option Q :=
  if leave (P x) then some (P x) else none

theorem merge_eq {P : X → Q} {leave : Q → Bool} {x y : X}
    (s : merge P leave x = merge P leave y) :
    P x = P y ∨ (leave (P x) = false ∧ leave (P y) = false) := by
  unfold merge at s
  cases a : leave (P x) <;> cases b : leave (P y) <;> simp [a,b] at s ⊢
  all_goals assumption

theorem merge_read {P : X → Q} {leave : Q → Bool} {K : X → Prop} {out : X → B}
    (old : ∀ x y, P x = P y → out x = out y)
    (inside : ∀ x, leave (P x) = false → K x)
    (valid : ∀ x y, K x → K y → out x = out y)
    {x y} (t : merge P leave x = merge P leave y) : out x = out y := by
  rcases merge_eq t with s|⟨a,b⟩
  · exact old _ _ s
  · exact valid _ _ (inside _ a) (inside _ b)

/-- A common action from the exceptional face must either enter
    one old class or stay in that face. The latter is excluded by observation. -/
theorem merge_step {P : X → Q} {leave : Q → Bool} {K : X → Prop} {step : X → X → Prop}
    (old : ∀ x y i j, step x i → step y j → P x = P y → P i = P j)
    (inside : ∀ x, leave (P x) = false → K x)
    (targets : ∀ x y i j, step x i → step y j → K x → K y → P i = P j ∨ K i)
    (apart : ∀ x y, step x y → K x → ¬ K y)
    {x y i j} (a : step x i) (b : step y j) (t : merge P leave x = merge P leave y) :
    merge P leave i = merge P leave j := by
  suffices P i = P j by simp [merge,this]
  rcases merge_eq t with s|⟨h,g⟩
  · exact old _ _ _ _ a b s
  · rcases targets _ _ _ _ a b (inside _ h) (inside _ g) with e|u
    · exact e
    · exact False.elim (apart _ _ a (inside _ h) u)

/-- A propagated code witnessing an entire missed class cannot also
    witness a point which excludes the other side in any exterior context. -/
theorem exclude {R : X → Y → Q → Prop}
    {u v x p n : X} {f : Q → Q} {h k : Y → Q} {K : Y → Prop}
    (split : ∀ y q, R x y q → q = h y ∨ q = k y)
    (other : ∀ y, R n y (k y))
    (apart : ∀ i j q, R p i q → R n j q → False)
    (path : ∀ y q, R u y q → R x y (f q))
    (test : ∀ y q, R v y q → R p y (f q))
    (missed : ¬ ∃ q, ∀ y, K y → h y = q)
    {s} (line : ∀ y, K y → R u y s) {z} (over : R v z s) : False := by
  apply missed
  refine ⟨f s,?_⟩
  intro y hy
  rcases split y _ (path y _ (line y hy)) with e|e
  · exact e.symm
  · exact False.elim (apart z y (k y) (e ▸ test z s over) (other y))

/-- An extra witness cannot meet a horizontal block away from its own
    anchor, provided that the entire block cannot be extended there. -/
theorem whole_exclusion {R : X → Y → Q → Prop} {H : X → Prop}
    {u v : X} {s : Q} (uLive : ∃ y, R u y s)
    (outside : (∃ t, ∀ x, H x → R x t s) → H u)
    (inside : H u → H v)
    (no : ∀ y, R u y s → ∀ z, ¬ R v z s)
    (meet : ∃ t, ∀ x, H x → R x t s) : False := by
  obtain ⟨i,a⟩ := uLive
  have V := inside (outside meet)
  obtain ⟨j,b⟩ := meet
  exact no i a j (b v V)

/-- Fixing one representative in each direction separates witnesses
    even when their anchor moves to another copy. -/
theorem crossing {R : X → Y → Q → Prop} {H : X → Prop} {K : Y → Prop}
    {u : X} {v : Y} {s : Q}
    (a : ∀ x, H x → R x v s) (b : ∀ y, K y → R u y s)
    (left : (∀ x, H x → R x v s) → (∀ y, K y → R u y s) → H u)
    (right : ∀ x, H x → R x v s → (∀ y, K y → R x y s) → K v) :
    H u ∧ K v := by
  have c := left a b
  exact ⟨c,right u c (a u c) b⟩

theorem distinct_cells {f : X → Y → Q} {x x' : X} {y y' : Y}
    (same : ∀ z, f x z ≠ f x' z)
    (isolated : ∀ s t, f s y = f t y' → y = y') :
    f x y ≠ f x' y' := by
  intro e
  have := isolated x x' e
  subst y'
  exact same _ e

end TwoPrices
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.TwoPrices.merge_eq
#print axioms Spectrum.History.Counter.TwoPrices.merge_read
#print axioms Spectrum.History.Counter.TwoPrices.merge_step
#print axioms Spectrum.History.Counter.TwoPrices.exclude
#print axioms Spectrum.History.Counter.TwoPrices.whole_exclusion
#print axioms Spectrum.History.Counter.TwoPrices.crossing
#print axioms Spectrum.History.Counter.TwoPrices.distinct_cells
