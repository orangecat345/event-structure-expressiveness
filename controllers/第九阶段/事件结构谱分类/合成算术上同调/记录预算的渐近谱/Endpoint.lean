import Std
namespace Spectrum.History.Counter

namespace Exchange
/-- Pairwise rearrangement, allowing repeated middle indices. -/
theorem matching (g h u v : Nat) (hg : g ≤ h) (hu : u ≤ v) :
    min g v + min h u ≤ min g u + min h v := by omega

/-- Numerator loss cannot exceed the sum of the losses in the two inputs. -/
theorem change (g d a b : Nat) :
    min g d ≤ min a b + (g-a) + (d-b) := by omega

/-- If the old and new minima use the first coordinate, all the loss
    is paid by the first coordinate. -/
theorem crossLeft (g d a b : Nat)
    (cut : g ≤ d) (up : d ≤ b) (down : a ≤ g) :
    min a b + ((g-a)+(d-b)) = min g d := by omega

theorem crossRight (g d a b : Nat)
    (cut : d ≤ g) (up : g ≤ a) (down : b ≤ d) :
    min a b + ((g-a)+(d-b)) = min g d := by omega

/-- The rational comparison is expressed with denominators cleared. -/
theorem improve {x y x' y' : Nat}
    (le : y ≤ x) (cost : y' ≤ y) (balance : x+y' ≤ x'+y) :
    x*y' ≤ x'*y := by
  have h₁ := Nat.mul_le_mul_right y balance
  have h₂ := Nat.mul_le_mul_right (y-y') le
  rw [Nat.add_mul,Nat.add_mul] at h₁
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  rw [Nat.mul_comm y' y] at h₁
  have h₃ := Nat.mul_le_mul_left x cost
  have h₄ := Nat.mul_le_mul_left y cost
  omega

structure Slot where
  g : Nat
  d : Nat
  a : Nat
  b : Nat
  w : Nat

def value (l : List Slot) (z : Slot → Nat) : Nat := (l.map (fun s => s.w * z s)).sum
def num (l : List Slot) := value l (fun s => min s.g s.d)
def after (l : List Slot) := value l (fun s => min s.a s.b)
def lost (l : List Slot) := value l (fun s => (s.g-s.a)+(s.d-s.b))

theorem allLoss (l : List Slot) : num l ≤ after l + lost l := by
  induction l with
  | nil => simp [num,after,lost,value]
  | cons s l ih =>
    have u := Nat.mul_le_mul_left s.w (change s.g s.d s.a s.b)
    simp only [Nat.mul_add] at u
    simp only [num,after,lost,value,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem endpoint (l : List Slot) (y z : Nat)
    (rearrange : y ≤ num l) (cross : z + lost l = y) :
    num l * z ≤ after l * y := by
  have h := allLoss l
  exact improve rearrange (by omega) (by omega)

end Exchange
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Exchange.matching
#print axioms Spectrum.History.Counter.Exchange.change
#print axioms Spectrum.History.Counter.Exchange.crossLeft
#print axioms Spectrum.History.Counter.Exchange.crossRight
#print axioms Spectrum.History.Counter.Exchange.improve
#print axioms Spectrum.History.Counter.Exchange.allLoss
#print axioms Spectrum.History.Counter.Exchange.endpoint
