import Std
namespace Spectrum.History.Counter

namespace Recovery
/-- Clearing denominators in the two measurements uses Z=H*D,
    where a is the first column and b is the best competing scaled column. -/
def takePrice (D H a b : Nat) := min (D * (H*a)) (D*b)
def moved (D H a b : Nat) := min (D * (H*a)+a) (D*b)
def winner (H a b : Nat) := if H*a < b then a else 0

theorem delta {D H a b : Nat} (cap : a ≤ D) :
    moved D H a b = takePrice D H a b + winner H a b := by
  unfold moved takePrice winner
  by_cases h : H*a < b
  · have z := Nat.mul_le_mul_left D h
    change D * (H*a+1) ≤ D*b at z
    rw [Nat.mul_add,Nat.mul_one] at z
    simp only [h, ↓reduceIte]
    omega
  · have z := Nat.mul_le_mul_left D (Nat.le_of_not_lt h)
    simp only [h, ↓reduceIte]
    omega

def total (f : Nat → Nat → Nat) (l : List (Nat × Nat)) :=
  (l.map fun p => f p.1 p.2).sum

theorem mass {D H : Nat} (l : List (Nat × Nat))
    (bound : ∀ p ∈ l, p.1 ≤ D) :
    total (moved D H) l = total (takePrice D H) l + total (winner H) l := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    have bs : ∀ q ∈ l, q.1 ≤ D :=
      fun q h => bound q (List.mem_cons_of_mem p h)
    have join := ih bs
    have first := delta (H:=H) (b:=p.2) (bound p (by simp))
    simp only [total,List.map_cons,List.sum_cons] at join ⊢
    omega

theorem readsEqual {D H : Nat} (l r : List (Nat × Nat))
    (lcap : ∀ p ∈ l, p.1 ≤ D) (rcap : ∀ p ∈ r, p.1 ≤ D)
    (before : total (takePrice D H) l = total (takePrice D H) r)
    (after : total (moved D H) l = total (moved D H) r) :
    total (winner H) l = total (winner H) r := by
  rw [mass l lcap,mass r rcap,before] at after
  omega

/-- If the capacities for two different new factors both exceed sqrt(W),
    compacting both is impossible. -/
theorem exclusive {p q w : Nat} (a : w < p*p) (b : w < q*q) :
    w < p*q := by
  rcases Nat.le_total p q with h|h
  · exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_left _ h)
  · exact Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right _ h)

/-- Cardinal obstruction, independent of the table parameters. -/
theorem cover {n r : Nat} (capacities : List Nat) (choices : capacities.length ≤ 2^r)
    (tight : ∀ j : Nat, j ≤ n → j ∈ capacities) : n+1 ≤ 2^r := by
  have h := (List.nodup_range (n := n+1)).length_le_of_subset (l₂:=capacities)
    (fun {j} m => tight j (by have := List.mem_range.mp m; omega))
  rw [List.length_range] at h
  omega

end Recovery
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Recovery.delta
#print axioms Spectrum.History.Counter.Recovery.mass
#print axioms Spectrum.History.Counter.Recovery.readsEqual
#print axioms Spectrum.History.Counter.Recovery.exclusive
#print axioms Spectrum.History.Counter.Recovery.cover
