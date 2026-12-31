import Std
/-! Closed-form charge estimates and the final integer inequalities for
    widths 4 through 7. All inequalities use integer-scaled averages. -/
namespace Middle

/-- The triangle debit and the planes lost at a missing pair of blocks.
a is the number of missing active pairs with a predecessor, b the number
of missing terminal pairs, e the number of remaining adjacent gaps. -/
theorem triangle {a b e : Nat} (parent : 3*b ≤ a) (edge : e ≤ 2*b) :
    11*b+26*e ≤ 21*a ∧ 13*b+22*e ≤ 19*a := by omega

theorem individual {charge : Nat}
    (bill : charge+8+3 = 36 ∨ charge+12+3 = 36 ∨ charge+16+3 = 40) :
    21 ≤ charge := by omega

theorem dual {d F budget row col z : Nat}
    (right : 8*z ≤ row+budget)
    (left : col ≤ d*F)
    (same : row = col) :
    8*z ≤ d*F+budget := by omega

theorem fourth {F e : Nat}
    (h : 8*897 ≤ 6*F+26*6*e) : 1196 ≤ F+26*e := by omega
theorem seventh {F e : Nat}
    (h : 8*12 ≤ F+26*e) : 96 ≤ F+26*e := by omega

/-- The second premise refers only to the complete leaves below the
    strict residual threshold, not to all rows or columns. -/
theorem fifth {F e N L : Nat}
    (h : 6*(F+22*e) = 8*480+L)
    (search : L < 312 → 704 ≤ F+22*e+N) :
    692 ≤ F+22*e+N := by omega
theorem sixth {F e N L : Nat}
    (h : 5*(F+22*e) = 8*256+L)
    (search : L < 42 → F+22*e = 417 ∧ N = 8) :
    418 ≤ F+22*e+N := by omega

theorem squeeze {M target scale total : Nat}
    (s : 0 < scale)
    (lower : 125000*scale+total ≤ M*scale)
    (sum : target*scale ≤ total)
    (upper : M ≤ 125000+target) :
    M = 125000+target := by
  apply Nat.le_antisymm upper
  apply Nat.le_of_mul_le_mul_right _ s
  rw [Nat.add_mul]
  omega

theorem budgets {m : Nat} (h : m = 52*2516) :
    m + 240 = 2^17 ∧ 2^16 < m ∧ 2^17+2984 = 52*2578 ∧
      m+4368 = 50*52^2 := by omega

#print axioms Middle.triangle
#print axioms Middle.individual
#print axioms Middle.dual
#print axioms Middle.fourth
#print axioms Middle.fifth
#print axioms Middle.sixth
#print axioms Middle.seventh
#print axioms Middle.squeeze
#print axioms Middle.budgets
end Middle
