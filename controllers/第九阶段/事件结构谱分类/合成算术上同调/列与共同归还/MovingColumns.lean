import Std
namespace Spectrum.History.Counter

namespace MovingColumns

variable {X Y C : Type}

/-- If the second input alphabet is total and strongly connected, any
    overlap of two row palettes forces one palette into the other. -/
def inside (f : X → Y → C) (a b : X) : Prop :=
  ∀ u, ∃ v, f a u = f b v

theorem full {f : X → Y → C}
    (steer : ∀ i u : Y, ∃ s : Y → Y, s i = u ∧
      ∀ a b p q, f a p = f b q → f a (s p) = f b (s q))
    {a b i j} (eq : f a i = f b j) :
    inside f a b ∧ inside f b a := by
  constructor
  · intro u
    obtain ⟨s,g,h⟩ := steer i u
    have v := h a b i j eq
    exact ⟨s j, g ▸ v⟩
  · intro v
    obtain ⟨s,g,h⟩ := steer j v
    have w := h b a j i eq.symm
    exact ⟨s i, g ▸ w⟩

theorem update {f : X → Y → C} {a b a' b' : X}
    (h : inside f a b)
    (step : ∀ i j, f a i = f b j → f a' i = f b' j) : inside f a' b' := by
  intro i
  obtain ⟨j,e⟩ := h i
  exact ⟨j,step i j e⟩

/-- Translating one equality around a product of clock cycles. -/
theorem orbit {T : Type} (f : T → C) (shift : T → T)
    (step : ∀ a b, f a = f b → f (shift a) = f (shift b))
    (v : Nat → T) (succ : ∀ i, v (i+1) = shift (v i))
    (eq : f (v 0) = f (v 1)) (m : Nat) : f (v 0) = f (v m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have t := step _ _ ih
    rw [← succ 0, ← succ m] at t
    exact eq.trans t

theorem escape {p h : Nat} (size : 7 ≤ p) (lo : 1 ≤ h) (hi : h ≤ 2) :
    ∃ m, 3 ≤ m*h ∧ m*h ≤ p-3 := by
  by_cases e : h=1
  · exact ⟨3, by omega, by omega⟩
  · exact ⟨2, by omega, by omega⟩

theorem count {p : Nat} :
    2*p*(88+14)=51*(4*p) ∧ 2*p*88=44*(4*p) := by omega

theorem bits : (2:Nat)^10 < 51*40 ∧ (51:Nat)*40 ≤ 2^11 ∧
    (2:Nat)^11 < 52*40 ∧ (52:Nat)*40 ≤ 2^12 := by decide

theorem powers (m n : Nat) :
    (51*m)^n = 51^n*m^n ∧ (44*m)^n = 44^n*m^n :=
    ⟨Nat.mul_pow _ _ _,Nat.mul_pow _ _ _⟩

end MovingColumns
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.MovingColumns.full
#print axioms Spectrum.History.Counter.MovingColumns.update
#print axioms Spectrum.History.Counter.MovingColumns.orbit
#print axioms Spectrum.History.Counter.MovingColumns.escape
#print axioms Spectrum.History.Counter.MovingColumns.count
#print axioms Spectrum.History.Counter.MovingColumns.bits
#print axioms Spectrum.History.Counter.MovingColumns.powers
