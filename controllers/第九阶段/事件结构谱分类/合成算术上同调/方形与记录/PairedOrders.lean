import Std
namespace Spectrum.History.Counter

namespace SquareBudget

theorem count {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have p : ((List.finRange a).map f).Nodup :=
    List.Pairwise.map f (fun _ _ u e => u (h e)) (List.nodup_finRange a)
  have v := p.length_le_of_subset (l₂ := List.finRange b)
    (fun {_} _ => List.mem_finRange _)
  simpa using v

/-- At most q strict increases can be paid for. No limiting argument. -/
theorem plateau (d : Nat → Nat) (q : Nat) (cap : d (q+1) ≤ q) :
    ∃ r, r ≤ q ∧ d (r+1) ≤ d r := by
  apply Classical.byContradiction
  intro h
  have go : ∀ r, r ≤ q+1 → r ≤ d r := by
    intro r
    induction r with
    | zero => intro; omega
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b : ¬d (i+1) ≤ d i := fun g => h ⟨i, by omega, g⟩
      omega
  have z := go (q+1) (by omega)
  omega

/-- Code equality before a test preserves equality on every common word. -/
theorem follow {S A : Type} (step : S → A → S) (u v : S)
    (h : u=v) (word : List A) : word.foldl step u = word.foldl step v := by
  rw [h]

/-- i and j index choices of terminal orders. The same actual end ideal is
    assigned codes in Fin w. A second history with the same starting code
    admits a deterministic probe family separating the choices. -/
theorem width {p w : Nat} {S : Type} (realCode : Fin w → S)
    (actual : Fin p → Fin w) (other : Fin p → S)
    (agree : ∀ i, realCode (actual i) = other i)
    (tests : ∀ i j, i ≠ j → ∃ probe : S → Bool, probe (other i) ≠ probe (other j)) :
    p ≤ w := by
  apply count actual
  intro i j h
  by_cases e : i=j
  · exact e
  obtain ⟨test,ne⟩ := tests i j e
  apply False.elim
  apply ne
  rw [← agree i, ← agree j, h]

/-- Encode the two groups of choices by a single finite index. If the two
    local choices agree and the other coordinates differ, the crossed pair
    has one more distinct coordinate than the original pair. -/
theorem price {n k cur nxt : Nat} {Hot Cold : Type}
    (z : Fin n → Hot × Cold) (distinct : Function.Injective z)
    (c : Fin n → Fin k)
    (hot : ∀ i j, c i = c j → (z i).1=(z j).1)
    (cross : ∀ i j, c i = c j → (z i).2 ≠ (z j).2 → cur+1 ≤ nxt)
    (stop : nxt ≤ cur) : n ≤ k := by
  apply count c
  intro i j h
  apply distinct
  refine Prod.ext (hot i j h) ?_
  apply Classical.byContradiction
  intro bad
  have v := cross i j h bad
  omega

/-- The two bills below refer to the same set of coordinates. -/
structure Trial (n p k w cur nxt : Nat) where
  Hot : Type
  Cold : Type
  z : Fin n → Hot × Cold
  distinct : Function.Injective z
  c : Fin n → Fin k
  hot : ∀ i j, c i = c j → (z i).1=(z j).1
  cross : ∀ i j, c i = c j → (z i).2 ≠ (z j).2 → cur+1 ≤ nxt
  realCode : Fin w → Fin k
  actual : Fin p → Fin w
  other : Fin p → Fin k
  agree : ∀ i, realCode (actual i) = other i
  tests : ∀ i j, i ≠ j → ∃ probe : Fin k → Bool, probe (other i) ≠ probe (other j)

theorem both {H : Type} (cost multiplicity : H → Nat) (k w q : Nat)
    (stages : Nat → Nat) (cap : stages (q+1) ≤ q)
    (trials : ∀ r, r ≤ q → ∃ e, Nonempty
      (Trial (cost e) (multiplicity e) k w (stages r) (stages (r+1)))) :
    ∃ e, cost e ≤ k ∧ multiplicity e ≤ w := by
  obtain ⟨r,hr,h⟩ := plateau stages q cap
  obtain ⟨e,⟨T⟩⟩ := trials r hr
  exact ⟨e, price T.z T.distinct T.c T.hot T.cross h,
            width T.realCode T.actual T.other T.agree T.tests⟩

theorem sensitivity {x y : Nat} (ne : x<y) : (decide (x<x+1)) ≠ decide (y<x+1) := by
  have l : ¬ y<x+1 := by omega
  simp [l]

end SquareBudget
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.SquareBudget.count
#print axioms Spectrum.History.Counter.SquareBudget.plateau
#print axioms Spectrum.History.Counter.SquareBudget.follow
#print axioms Spectrum.History.Counter.SquareBudget.width
#print axioms Spectrum.History.Counter.SquareBudget.price
#print axioms Spectrum.History.Counter.SquareBudget.both
#print axioms Spectrum.History.Counter.SquareBudget.sensitivity
