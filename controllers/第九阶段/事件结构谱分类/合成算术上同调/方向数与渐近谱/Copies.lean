import Std
namespace Spectrum.History.Counter
namespace FaceSpectrum

/-- Apply the binomial operator (1+shift e)^n to w, evaluated at i. -/
def shiftSum (e : Nat) (w : Nat → Nat) : Nat → Nat → Nat
  | 0, i => w i
  | n+1, i => shiftSum e w n i + shiftSum e w n (i+e)

def Bound (h : Nat) (w : Nat → Nat) : Prop := ∀ i j, w (i+j) ≤ h^j * w i

variable {h a d : Nat} {w : Nat → Nat}

theorem geometric (h : Nat) : Bound h (fun i => h^i) := by
  intro i j
  change h^(i+j) ≤ h^j * h^i
  exact Nat.le_of_eq (by rw [Nat.pow_add,Nat.mul_comm])

theorem shifted (p : Bound h w) (a n : Nat) : Bound h (shiftSum a w n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    intro i j
    rw [shiftSum,shiftSum,Nat.mul_add,Nat.add_right_comm i j a]
    exact Nat.add_le_add (ih i j) (ih (i+a) j)

theorem singleStep (hh : 1 ≤ h) (less : a ≤ d) (p : Bound h w) (i : Nat) :
    (1+h^a)*(w i + w (i+d)) ≤ (1+h^d)*(w i + w (i+a)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le less
  have z := p (i+a) j
  rw [Nat.add_assoc] at z
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left z (w i)))
  rw [Nat.pow_add]
  have hp : 1 ≤ h^j := Nat.one_le_pow j h hh
  obtain ⟨u,q⟩ := Nat.exists_eq_add_of_le hp
  rw [q]
  have r := Nat.mul_le_mul_left u (p i a)
  grind

theorem binomialDomination (hh : 1 ≤ h) (less : a ≤ d) (p : Bound h w)
    (n i : Nat) :
    (1+h^a)^n * shiftSum d w n i ≤ (1+h^d)^n * shiftSum a w n i := by
  induction n generalizing i with
  | zero => simp [shiftSum]
  | succ n ih =>
    rw [shiftSum,shiftSum,Nat.pow_succ,Nat.pow_succ]
    have z := Nat.add_le_add (ih i) (ih (i+d))
    rw [← Nat.mul_add,← Nat.mul_add] at z
    have t := singleStep hh less (shifted p a n) i
    calc
      _ = (1+h^a) * ((1+h^a)^n * (shiftSum d w n i + shiftSum d w n (i+d))) :=
        by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ z
      _ = (1+h^d)^n * ((1+h^a) * (shiftSum a w n i + shiftSum a w n (i+d))) :=
        by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ t
      _ = _ := by ac_rfl

theorem binomialAttains (h a n i : Nat) :
    shiftSum a (fun j => h^j) n i = (1+h^a)^n * h^i := by
  induction n generalizing i with
  | zero => simp [shiftSum]
  | succ n ih =>
    rw [shiftSum,ih,ih,Nat.pow_succ,Nat.pow_add]
    grind

/-- All integer slope tests, with no truncation of the copy count. -/
theorem allCopies (hh : 1 ≤ h) (less : a ≤ d) (n t : Nat) :
    (∀ w, Bound h w → shiftSum d w n 0 ≤ t * shiftSum a w n 0) ↔
      (1+h^d)^n ≤ t * (1+h^a)^n := by
  constructor
  · intro z
    simpa [binomialAttains] using z _ (geometric h)
  · intro z w p
    have pos : 0 < (1+h^a)^n := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ _ := binomialDomination hh less p n 0
      _ ≤ _ := Nat.mul_le_mul_right _ z
      _ = _ := by ac_rfl

theorem nineFifths (n t : Nat) :
    (∀ w, Bound 2 w → shiftSum 3 w n 0 ≤ t * shiftSum 2 w n 0) ↔
       9^n ≤ t * 5^n := allCopies (h := 2) (a := 2) (d := 3) (by decide) (by decide) n t

end FaceSpectrum
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.FaceSpectrum.geometric
#print axioms Spectrum.History.Counter.FaceSpectrum.shifted
#print axioms Spectrum.History.Counter.FaceSpectrum.singleStep
#print axioms Spectrum.History.Counter.FaceSpectrum.binomialDomination
#print axioms Spectrum.History.Counter.FaceSpectrum.binomialAttains
#print axioms Spectrum.History.Counter.FaceSpectrum.allCopies
#print axioms Spectrum.History.Counter.FaceSpectrum.nineFifths
