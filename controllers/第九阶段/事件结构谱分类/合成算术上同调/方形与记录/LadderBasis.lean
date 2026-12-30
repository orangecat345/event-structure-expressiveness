import Std
namespace Spectrum.History.Counter

namespace SquareLadder

/-- Sum of the first n edge values. -/
def primitive (c : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => primitive c n + c n

def period (top bot v : Nat → Int) (i : Nat) :=
  bot i + v (i+1) - top i - v i

theorem horiz (a : Nat → Int) (i : Nat) :
    primitive a (i+1)-primitive a i=a i := by
  rw [primitive]
  omega

/-- Integrate along the two rails and the first vertical. The residual
    on a rung is the cumulative list of periods of the preceding squares. -/
theorem reconstruct (top bot v : Nat → Int) (i : Nat) :
    v i = v 0+primitive top i-primitive bot i+primitive (period top bot v) i := by
  induction i with
  | zero => simp [primitive]
  | succ i ih =>
    simp only [primitive, period] at *
    omega

theorem gradient (a b : Nat → Int) (i : Nat) :
    period (fun j => a (j+1)-a j) (fun j => b (j+1)-b j)
      (fun j => a j-b j) i = 0 := by
  simp only [period]
  omega

theorem integrate {top bot v : Nat → Int} {p : Nat}
    (zero : ∀ i, i+1<p → period top bot v i = 0) :
    ∀ i, i<p → v i = (v 0 + primitive top i) - primitive bot i := by
  intro i h
  have s : primitive (period top bot v) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [primitive, zero i h, ih (by omega)]
      omega
  rw [reconstruct top bot v i, s, Int.add_zero]

def probe (p t i : Nat) : Int := if i+t<p then 1 else 0

theorem unit (p t i : Nat) :
    period (fun _ => 0) (fun _ => 0) (probe p t) i =
      if i+t+1=p then -1 else 0 := by
  unfold period probe
  split <;> split <;> split <;> omega

theorem distinguish {p i j : Nat} (a : i<j) (b : j<p) :
    ∃ t, 0<t ∧ t<p ∧ probe p t i ≠ probe p t j := by
  refine ⟨p-j, by omega, by omega, ?_⟩
  unfold probe
  split <;> split <;> omega

theorem stairs (a : Nat → Int) (j : Nat) :
    primitive a (j+1) - primitive a j = a j := horiz a j

end SquareLadder
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.SquareLadder.horiz
#print axioms Spectrum.History.Counter.SquareLadder.reconstruct
#print axioms Spectrum.History.Counter.SquareLadder.gradient
#print axioms Spectrum.History.Counter.SquareLadder.integrate
#print axioms Spectrum.History.Counter.SquareLadder.unit
#print axioms Spectrum.History.Counter.SquareLadder.distinguish
#print axioms Spectrum.History.Counter.SquareLadder.stairs
