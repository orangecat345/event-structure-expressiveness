import Std
namespace Spectrum.History.Counter

namespace Backtrack
variable {I C : Type}

def sum (f : I → Nat) : List I → Nat
  | [] => 0
  | x :: xs => f x + sum f xs

theorem mono (l : List I) {f g : I → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    sum f l ≤ sum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    have tail := ih (fun j t => h j (by simp [t]))
    exact Nat.add_le_add (h i (by simp)) tail

theorem tight (l : List I) {f g : I → Nat} (h : ∀ i ∈ l, f i ≤ g i)
    (eq : sum f l = sum g l) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := h i (by simp)
    have b : ∀ j ∈ l, f j ≤ g j := fun j t => h j (by simp [t])
    have c := mono l b
    simp only [sum] at eq
    intro j hj
    rcases List.mem_cons.mp hj with rfl|t
    · omega
    · exact ih b (by omega) j t

theorem plus (l : List I) (f g : I → Nat) :
    sum (fun i => f i + g i) l = sum f l + sum g l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [sum,ih]; omega

theorem scale (l : List I) (f : I → Nat) (d : Nat) :
    sum (fun i => d * f i) l = d * sum f l := by
  induction l with
  | nil => simp [sum]
  | cons _ _ ih => simp [sum,ih,Nat.mul_add]

theorem flip (a : List I) (b : List C) (f : I → C → Nat) :
    sum (fun i => sum (f i) b) a =
    sum (fun c => sum (fun i => f i c) a) b := by
  induction a with
  | nil =>
    simp only [sum]
    induction b with
    | nil => rfl
    | cons c l ih => simpa only [sum,Nat.zero_add] using ih
  | cons i l ih => simp only [sum,plus,ih]

/-- The summed inequality can retain two kinds of slack. Index rows
    are the rotated cuts. Columns are the projection supports. -/
theorem aggregate (a : List I) (b : List C)
    (bill : I → C → Nat) (need gap : I → Nat) (cap miss : C → Nat)
    (lo : ∀ i ∈ a, need i + gap i ≤ sum (bill i) b)
    (hi : ∀ c ∈ b, sum (fun i => bill i c) a + miss c ≤ cap c) :
    sum need a + sum gap a + sum miss b ≤ sum cap b := by
  have L := mono a lo
  have H := mono b hi
  rw [plus,flip] at L
  rw [plus] at H
  exact Nat.le_trans (Nat.add_le_add_right L _) H

/-- All terms are integral after summing over the sixteen charts.
    extra counts regular-row excesses over the 16-chart baseline.
    bad counts all off-contact appearances. -/
theorem return_price {base d bad extra : Nat}
    (h : 16*126936000*d + 1968*extra + 984*bad ≤ 16*2952000*base) :
    43*d ≤ base ∧ (base = 43*d → bad = 0 ∧ extra = 0) ∧
    2*extra + bad ≤ 48000 * (base - 43*d) := by omega

theorem cyclic_price {book base d j : Nat}
    (h : 43*d ≤ base) (h' : base + (7+2*j)*d ≤ book) :
    (50+2*j)*d ≤ book ∧
    (book = (50+2*j)*d → base = 43*d ∧ base + (7+2*j)*d = book) := by
  simp only [Nat.add_mul] at *
  omega

theorem tensor_floor (n : Nat → Nat) (b : Nat → Nat)
    (initial : 1 ≤ b 0) (step : ∀ i, n i * b i ≤ b (i+1)) (q : Nat) :
    Nat.rec (motive := fun _ => Nat) 1 (fun i r => n i * r) q ≤ b q := by
  induction q with
  | zero => exact initial
  | succ i ih => exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (step i)

end Backtrack
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Backtrack.mono
#print axioms Spectrum.History.Counter.Backtrack.tight
#print axioms Spectrum.History.Counter.Backtrack.plus
#print axioms Spectrum.History.Counter.Backtrack.scale
#print axioms Spectrum.History.Counter.Backtrack.flip
#print axioms Spectrum.History.Counter.Backtrack.aggregate
#print axioms Spectrum.History.Counter.Backtrack.return_price
#print axioms Spectrum.History.Counter.Backtrack.cyclic_price
#print axioms Spectrum.History.Counter.Backtrack.tensor_floor
