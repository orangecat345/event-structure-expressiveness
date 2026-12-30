import Std
namespace Spectrum.History.Counter

namespace RigidCore

/-- If the dictionary leaves a code fixed under N, a true endpoint
    cannot use it. Endpoint labels have a separating test. -/
theorem noShadow {Q : Type} (tick : Q → Q)
    (classified : Q → Nat → Prop)
    (probe : ∀ c x y, classified c x → classified c y → x = y)
    (follow : ∀ c, classified c 0 → classified (tick c) 1)
    {c} (h : tick c = c) : ¬ classified c 0 := by
  intro a
  have b := follow c a
  rw [h] at b
  have t := probe c 0 1 a b
  omega

theorem normalized {Q Y : Type} (tick : Q → Q) (read : Q → Y)
    (real : Q → Y → Prop) (seen : Q → Nat → Prop)
    (turn : ∀ s, seen s 0 → seen (tick s) 1)
    (apart : ∀ s x y, seen s x → seen s y → x = y)
    (move : ∀ s y, real s y → read s ≠ y → ∃ t, tick t=t ∧ seen t 0)
    {s y} (a : real s y) : read s = y := by
  by_cases e : read s = y
  · exact e
  obtain ⟨t,k,z⟩ := move s y a e
  exact False.elim (noShadow tick seen apart turn k z)

theorem uniqueStep {Q X A : Type} (idOf : Q → X)
    (inject : Function.Injective idOf) (actual pred : Q → A → Q)
    (source : ∀ c a, idOf (actual c a) = idOf (pred c a)) :
    actual = pred := funext fun c => funext fun a => inject (source c a)

theorem products :
    (3:Nat)*3*14=2*7*9 ∧ (4:Nat)*4*15=3*8*10 ∧
    (2:Nat)^14 < 240*126 ∧ 240*126 ≤ 2^15 ∧
    (2:Nat)^13 < 240*63 ∧ 240*63 ≤ 2^14 := by decide

theorem arbitraryGap (d : Nat) :
    (240:Nat)*126^d=2^d*(240*63^d) := by
  have h : (126:Nat) = 2*63 := rfl
  rw [h, Nat.mul_pow, Nat.mul_left_comm]

end RigidCore
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.RigidCore.noShadow
#print axioms Spectrum.History.Counter.RigidCore.normalized
#print axioms Spectrum.History.Counter.RigidCore.uniqueStep
#print axioms Spectrum.History.Counter.RigidCore.products
#print axioms Spectrum.History.Counter.RigidCore.arbitraryGap
