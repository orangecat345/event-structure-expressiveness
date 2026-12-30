import Std
namespace Spectrum.History.Counter
namespace Third
variable {A B Q : Type}

/-- A collision relation all of whose edges contain one fixed point. -/
def Star (D : A → A → Prop) (c : A) :=
  ∀ x y, D x y → x = c ∨ y = c

theorem starOfCore (D : A → A → Prop) (c : A)
    (free : ∀ x y, x ≠ c → y ≠ c → ¬ D x y) : Star D c := by
  intro x y h
  by_cases k : x = c
  · exact .inl k
  · exact .inr (Classical.byContradiction (fun l => free x y k l h))

/-- Distinct representatives in the same class cannot be separated in one move.
    A common move on a collision edge would be forced back to the centre. -/
theorem starDisjointInputs {D : A → A → Prop} {c : A} (h : Star D c)
    (n : A) (g : D c n) (step : A → A → Prop)
    (keep : ∀ a b u v, D a b → step a u → step b v → D u v)
    (loop : ¬ step c c) (away : ¬ step n c) {u v : A} (a : step c u) (b : step n v) :
    False := by
  rcases h u v (keep c n u v g a b) with hu|hv
  · exact loop (hu ▸ a)
  · exact away (hv ▸ b)

def fuse [DecidableEq A] (c l x : A) := if x = c then l else x

theorem fuseMove [DecidableEq A] (c l : A) (step : A → A → Prop)
    (single : ∀ a u v, step a u → step a v → u = v)
    (disjoint : ∀ u v, step c u → step l v → False)
    {x y u v : A} (h : fuse c l x = fuse c l y) (a : step x u) (b : step y v) :
    fuse c l u = fuse c l v := by
  suffices u = v by rw [this]
  unfold fuse at h
  split at h <;> split at h <;> grind

theorem recoverIntersection [DecidableEq A] {c l r x y : A} (h : l ≠ r)
    (u : fuse c l x = fuse c l y) (v : fuse c r x = fuse c r y) : x = y := by
  unfold fuse at *
  split at u <;> split at v <;> grind

/-- Rectangular indexing has injective rows and columns. -/
structure Grid (f : A → B → Q) (D : A → A → Prop) (E : B → B → Prop) : Prop where
  first : ∀ x u y v, f x y = f u v → x ≠ u → y ≠ v ∧ D x u ∧ E y v
  second : ∀ x u y v, f x y = f u v → y ≠ v → x ≠ u

theorem twoStars {D : A → A → Prop} {E : B → B → Prop} {f : A → B → Q}
    (w : Grid f D E) {c : A} {d : B} (p : Star D c) (q : Star E d)
    {x u : A} {y v : B} (s : f x y = f u v) (diff : (x,y) ≠ (u,v)) :
    (x = c ∧ y = d) ∨ (x = c ∧ v = d) ∨ (u = c ∧ y = d) ∨ (u = c ∧ v = d) := by
  have h : x ≠ u := by
    intro k
    have j : y ≠ v := by intro l; exact diff (by rw [k,l])
    exact w.second x u y v s j k
  obtain ⟨_,a,b⟩ := w.first x u y v s h
  have := p x u a
  have := q y v b
  grind

theorem matchedLeaf {D : A → A → Prop} {E : B → B → Prop} {f : A → B → Q}
    (w : Grid f D E) (x u : A) (d y v : B)
    (h : f x y = f u d) (k : f x v = f u d) : y = v := by
  exact Classical.byContradiction (fun e => w.second x x y v (h.trans k.symm) e rfl)

/-- Among the cells outside the centre/centre position and an indexed
    centre/leaf row, the grid map is injective. -/
theorem starInjection {D : A → A → Prop} {E : B → B → Prop} {f : A → B → Q}
    (w : Grid f D E) {c : A} {d : B} (p : Star D c) (q : Star E d)
    (symmetric : ∀ y v, E y v → E v y)
    {x u : A} {y v : B} (s : f x y = f u v)
    (keepL : x = c → y ≠ d ∧ ¬ E d y)
    (keepR : u = c → v ≠ d ∧ ¬ E d v) : x = u ∧ y = v := by
  by_cases same : x = u
  · refine ⟨same,?_⟩
    exact Classical.byContradiction (fun e => w.second x u y v s e same)
  obtain ⟨_,a,b⟩ := w.first x u y v s same
  have pp := p x u a
  have qq := q y v b
  have bb := symmetric _ _ b
  grind

theorem baseTwoPrice {n : Nat} (h : 53 * 53 ≤ n + 1 + 1) : 2807 ≤ n := by omega
theorem fullTwoPrice {n : Nat} (h : 53 * 53 ≤ n + 1 + 7) : 2801 ≤ n := by omega

end Third
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Third.starOfCore
#print axioms Spectrum.History.Counter.Third.starDisjointInputs
#print axioms Spectrum.History.Counter.Third.fuseMove
#print axioms Spectrum.History.Counter.Third.recoverIntersection
#print axioms Spectrum.History.Counter.Third.twoStars
#print axioms Spectrum.History.Counter.Third.matchedLeaf
#print axioms Spectrum.History.Counter.Third.starInjection
#print axioms Spectrum.History.Counter.Third.baseTwoPrice
#print axioms Spectrum.History.Counter.Third.fullTwoPrice
