import Std

namespace PrimeGrouped
variable {Q : Type}

-- The ordinary slots can be changed one at a time with the control fixed.
-- On the all-representative face the control can then be changed as well.
theorem detour (a b c d : Q) (p : Q → Bool)
    (left : a=b) (bridge : b=c) (right : d=c)
    (positive : p a=true) (negative : p d=false) : False := by
  rw [left,bridge,← right,negative] at positive
  contradiction

def image (f : Q → Q) (S : Q → Prop) (y : Q) := ∃ x, S x ∧ f x = y
def diff (S R : Q → Prop) (x : Q) := S x ∧ ¬R x
def seen (reset : Bool) (S R : Q → Prop) (x : Q) :=
  reset = false ∧ diff S R x

-- Merging local updates can remove a distinction. Recompute the difference
-- against the updated representative set after each step.
theorem advance (f : Q → Q) (reset : Bool) (S R : Q → Prop) :
    seen reset (image f S) (image f R) =
      diff (image f (seen reset S R)) (image f R) := by
  funext y
  apply propext
  constructor
  · rintro ⟨z,⟨x,h,rfl⟩,avoid⟩
    exact ⟨⟨x,⟨z,h,fun hx => avoid ⟨x,hx,rfl⟩⟩,rfl⟩,avoid⟩
  · rintro ⟨⟨x,⟨z,h,_⟩,rfl⟩,avoid⟩
    exact ⟨z,⟨x,h,rfl⟩,avoid⟩

def add (S : Q → Prop) (v : Q) (x : Q) := S x ∨ x=v

theorem representative (reset : Bool) (S R : Q → Prop) (v : Q) (mem : R v) :
    seen reset (add S v) R = seen reset S R := by
  funext x
  apply propext
  unfold seen add diff
  grind

theorem clear (S R : Q → Prop) : seen true S R = (fun _ => False) := by
  funext x
  simp [seen]

theorem detect (S R : Q → Prop) (w : ∃ x, S x ∧ ¬ R x) :
    seen true S R ≠ seen false S R := by
  obtain ⟨x,h,m⟩ := w
  intro e
  have y := congrFun e x
  simp [seen,diff,h,m] at y

-- A selected control representative adds no unseen colour, even if
-- it is the first selection and the old code does not record its position.
theorem first (R : Q → Prop) (v : Q) (mem : R v) :
    seen false (fun x => x=v) R = seen true (fun x => x=v) R := by
  funext x
  apply propext
  unfold seen diff
  grind

#print axioms detour
#print axioms advance
#print axioms representative
#print axioms clear
#print axioms detect
#print axioms first
end PrimeGrouped
