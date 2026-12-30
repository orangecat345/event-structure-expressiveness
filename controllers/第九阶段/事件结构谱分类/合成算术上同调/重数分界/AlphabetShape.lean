import Std
namespace Spectrum.History.Counter

namespace Shape
set_option maxHeartbeats 800000

/-- If a relation is normalized with 0 ≤ u < p, a negative v either
    contradicts the packing bound or hits an actual cut. -/
theorem lies_in_box {p q d u v : Int} (hp : 0<p) (hq : 0<q)
    (hd : 0≤d) (hu : 0≤u) (hu' : u<p) (hv : v<0)
    (size : 0 ≤ q*u+p*v) :
    0 < q+v ∧ q+v<q ∧
    (p+d+u,q+d+v)=(p+u+d,(q+v)+d) ∧ 0<p+u+d := by
  have w : 0 < q+v := by
    apply Int.lt_of_not_ge
    intro neg
    have z := Int.mul_le_mul_of_nonneg_left neg (Int.le_of_lt hp)
    have s := Int.mul_lt_mul_of_pos_left hu' hq
    rw [Int.mul_zero,Int.mul_add,Int.mul_comm p q] at z
    omega
  constructor
  · exact w
  constructor
  · omega
  exact ⟨by simp only [Prod.mk.injEq];omega, by omega⟩

/-- A relation with positive coefficient on the second lattice row
    overshoots at least one of the two rectangle widths. -/
theorem no_wrap {p q d u v s t : Int} (hp : 0<p) (hq : 0<q)
    (hd : 0≤d) (hu : 0≤u) (hv : 0≤v) (hs : 0<s)
    (x : s*(p+d+u)+t*p < 2*p+d) (y : s*(q+d+v)-t*q < q+d) : False := by
  have a := Int.mul_le_mul_of_nonneg_right (show 1≤s by omega) (show 0≤p+d+u by omega)
  have b := Int.mul_le_mul_of_nonneg_right (show 1≤s by omega) (show 0≤q+d+v by omega)
  rw [Int.one_mul] at a b
  have h : 1 ≤ t := by
    apply Int.le_of_not_gt
    intro lo
    have z := Int.mul_le_mul_of_nonneg_right (show t ≤ 0 by omega) (Int.le_of_lt hq)
    rw [Int.zero_mul] at z
    omega
  have z := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp)
  rw [Int.one_mul] at z
  omega

theorem first_index (p q d u v : Nat) :
    p*(q+d+v) + q*(p+d+u) = 2*p*q+d*(p+q)+q*u+p*v := by
  simp only [Nat.mul_add]
  rw [show 2*p*q=p*q+p*q by rw [Nat.mul_assoc,Nat.two_mul],
    Nat.mul_comm q p,Nat.mul_comm d p,Nat.mul_comm d q]
  omega

theorem first_jump {p q u v : Nat} (pos : 0<u ∨ 0<v) :
    min p q ≤ q*u+p*v := by
  rcases pos with h|h
  · have f := Nat.mul_le_mul_left q (show 1≤u by omega)
    rw [Nat.mul_one] at f
    omega
  · have f := Nat.mul_le_mul_left p (show 1≤v by omega)
    rw [Nat.mul_one] at f
    omega
end Shape
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Shape.lies_in_box
#print axioms Spectrum.History.Counter.Shape.no_wrap
#print axioms Spectrum.History.Counter.Shape.first_index
#print axioms Spectrum.History.Counter.Shape.first_jump
