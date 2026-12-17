import Std
namespace Persistent

variable {Q H K E : Type}
-- Q is a code in the two-copy slice. H is a history of the extra copy.
-- A step exists if at least one representative admits it.
inductive Apart (bad : Q → Q → Prop) (step : Q → E → Q → Prop) : Q → Q → Prop
  | base {x y} : bad x y → Apart bad step x y
  | back {x y x' y' e} : step x e x' → step y e y' →
      Apart bad step x' y' → Apart bad step x y

theorem lift_apart (bad : Q → Q → Prop) (step : Q → E → Q → Prop)
    (lift : H → Q → K) (update : E → K → K)
    (immediate : ∀ x y, bad x y → ∀ h g, lift h x ≠ lift g y)
    (square : ∀ x e z, step x e z → ∀ h, lift h z = update e (lift h x))
    {x y} (ne : Apart bad step x y) :
    ∀ h g, lift h x ≠ lift g y := by
  induction ne with
  | base b => exact immediate _ _ b
  | back s t _ ih =>
    intro h g eq
    apply ih h g
    rw [square _ _ _ s h,square _ _ _ t g,eq]

theorem three_copies (total e d u f : Nat)
    (partition : total = e + d + u)
    (dm : 9 ≤ d) (fm : 9 ≤ f)
    (two : f ≤ 2*u)
    (table : e ≤ 12 → 18 ≤ e + u) :
    27 ≤ total := by omega

#print axioms lift_apart
#print axioms three_copies
end Persistent
