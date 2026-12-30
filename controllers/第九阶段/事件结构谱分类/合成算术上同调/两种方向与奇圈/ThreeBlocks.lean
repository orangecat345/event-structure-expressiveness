import PureClosure
namespace Spectrum.History.Counter
namespace Odd
/-- Removal of a named pending bit. Both the guard and the update matter. -/
abbrev drop (k x y : Nat) := x.testBit k = true ∧ y = x - 2^k

variable {r : Nat → Nat → Prop}
theorem together37 (s : Stable drop r) (g : r 119 123) : r 87 91 :=
  s.step (a := 5) g (by decide) (by decide)

theorem firstCollision (s : Stable drop r) (f : r 79 221) (g : r 119 123) :
    r 197 201 := by
  have a : r 71 75 := s.step (a := 4) (together37 s g) (by decide) (by decide)
  have b : r 75 217 := s.step (a := 2) f (by decide) (by decide)
  have c : r 71 213 := s.step (a := 3) f (by decide) (by decide)
  have d := s.trans (s.symm c) (s.trans a b)
  exact s.step (a := 4) d (by decide) (by decide)

theorem secondCollision (s : Stable drop r) (f : r 95 253) (g : r 119 123) :
    r 197 201 := by
  have b : r 91 249 := s.step (a := 2) f (by decide) (by decide)
  have c : r 87 245 := s.step (a := 3) f (by decide) (by decide)
  have d := s.trans (s.symm c) (s.trans (together37 s g) b)
  have e : r 213 217 := s.step (a := 5) d (by decide) (by decide)
  exact s.step (a := 4) e (by decide) (by decide)

theorem forbiddenThree (s : Stable drop r)
    (g28 : ∀ y, r 197 y → y ∈ ([115,179,197,198] : List Nat))
    (g37 : r 119 123) (one : r 79 221 ∨ r 95 253) : False := by
  have h : r 197 201 := one.elim (fun f => firstCollision s f g37)
      (fun f => secondCollision s f g37)
  have bad := g28 201 h
  simp at bad

theorem forbiddenOne (s : Stable drop r) (f : r 175 253) (g : r 95 254) :
    r 15 252 := by
  have a : r 47 125 := s.step (a := 7) f (by decide) (by decide)
  have b : r 15 93 := s.step (a := 5) a (by decide) (by decide)
  have c : r 93 252 := s.step (a := 1) g (by decide) (by decide)
  exact s.trans b c

def avoids (a b c d : Bool) :=
  decide (¬ (a = d ∧ (a = b ∨ a = c)))

theorem fiveOfEight (a : Bool) :
    (([true,false] : List Bool).flatMap (fun b =>
      [true,false].flatMap (fun c => [true,false].map (fun d => avoids a b c d)))).count true = 5 := by
  cases a <;> decide

end Odd
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Odd.together37
#print axioms Spectrum.History.Counter.Odd.firstCollision
#print axioms Spectrum.History.Counter.Odd.secondCollision
#print axioms Spectrum.History.Counter.Odd.forbiddenThree
#print axioms Spectrum.History.Counter.Odd.forbiddenOne
#print axioms Spectrum.History.Counter.Odd.fiveOfEight
