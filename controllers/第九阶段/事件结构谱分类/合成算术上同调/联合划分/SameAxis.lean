import Std
namespace Spectrum.History.Counter

namespace Axis

variable {X Y Q : Type} {f : X → Y → Q}
def Uniform (f : X → Y → Q) : Prop :=
  ∀ y y', ∃ g : Q → Q, ∀ x, g (f x y) = f x y'

def Same (f : X → Y → Q) (x x' : X) : Prop := ∀ y, f x y = f x' y
def Diag (f : X → Y → Q) (x x' : X) : Prop :=
  ¬ Same f x x' ∧ ∃ y y', f x y = f x' y'

theorem propagate (m : Uniform f) {x x' : X} {y : Y}
    (e : f x y = f x' y) : Same f x x' := by
  intro y'
  obtain ⟨g, h⟩ := m y y'
  rw [← h x, ← h x', e]

theorem swap {x x' : X} (a : Diag f x x') : Diag f x' x := by
  obtain ⟨b,i,j,h⟩ := a
  exact ⟨fun k => b fun y => (k y).symm, j,i,h.symm⟩

theorem lift_left {x x' z : X} (a : Same f x x') (b : Diag f x' z) :
    Diag f x z := by
  obtain ⟨c,i,j,h⟩ := b
  exact ⟨fun k => c fun y => (a y).symm.trans (k y),i,j,(a i).trans h⟩

theorem common {x x' z z' : X} {g : Q → Q}
    (l : ∀ y, g (f x y) = f z y) (r : ∀ y, g (f x' y) = f z' y)
    (a : Same f x x') : Same f z z' := by
  intro y
  rw [← l y, ← r y, a y]

/-- A collision cannot collapse along a local common action.
The return path uses strong connectivity in X and Y separately. -/
theorem common_diag (rows : Uniform f) (cols : Uniform (fun y x => f x y))
    {x x' z z' : X} {g : Q → Q}
    (l : ∀ y, g (f x y) = f z y) (r : ∀ y, g (f x' y) = f z' y)
    (a : Diag f x x') : Diag f z z' := by
  obtain ⟨b,i,j,h⟩ := a
  have k : f z i = f z' j := by rw [← l, ← r, h]
  refine ⟨?_,i,j,k⟩
  intro q
  have back : f x' i = f x' j := propagate (f := fun y x => f x y)
    cols ((q i).symm.trans k) x'
  exact b (propagate rows (h.trans back.symm))

/-- All states used when a new loop is started are already on the stable tail.
A unique tail code at the common reset forces the same start, hence the same run. -/
theorem same_start {I : Type} {early late : I → Q} {i : I}
    (used : ∃ j, early i = late j)
    (obs : I → Prop) (out : ∀ j, early i = late j → obs j)
    (unique : ∀ j, obs j → late j = late i)
    (path : ∀ j, ∃ g : Q → Q, g (early i) = early j ∧ g (late i) = late j) :
    ∀ j, early j = late j := by
  obtain ⟨k, h⟩ := used
  have s := h.trans (unique k (out k h))
  intro j
  obtain ⟨g, a, b⟩ := path j
  rw [← a, ← b, s]

/-- A repetition of one coordinate is inherited by every later vector. -/
theorem repeat_right {I : Type} {p : Nat → I → Q} {a b : Nat} {i : I}
    (ext : ∀ j k, ∃ g : Q → Q, ∀ n, g (p n i) = p (n+k) j)
    (h : p a i = p b i) (j k) : p (a+k) j = p (b+k) j := by
  obtain ⟨g,s⟩ := ext j k
  rw [← s, ← s, h]
end Axis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Axis.propagate
#print axioms Spectrum.History.Counter.Axis.swap
#print axioms Spectrum.History.Counter.Axis.lift_left
#print axioms Spectrum.History.Counter.Axis.common
#print axioms Spectrum.History.Counter.Axis.common_diag
#print axioms Spectrum.History.Counter.Axis.same_start
#print axioms Spectrum.History.Counter.Axis.repeat_right
