import Std
namespace Spectrum.History.Counter
namespace Period

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def mass (x : Four) := x.a + x.b + x.c + x.d

def twoRows (n : Nat) (x y : Four) :=
  n ≤ x.a+y.a+x.b+y.b ∧ n ≤ x.a+y.a+x.c+y.c ∧ n ≤ x.a+y.a+x.d+y.d ∧
  n ≤ x.b+y.b+x.c+y.c ∧ n ≤ x.b+y.b+x.d+y.d ∧ n ≤ x.c+y.c+x.d+y.d

def grid (n : Nat) (x y z w : Four) :=
  twoRows n x y ∧ twoRows n x z ∧ twoRows n x w ∧
  twoRows n y z ∧ twoRows n y w ∧ twoRows n z w

def squareFee (n : Nat) := if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 3

theorem pair_bound {n : Nat} (x y : Four) (h : twoRows n x y) :
    2*n ≤ mass x + mass y ∧
    (mass x + mass y = 2*n → 2*(x.a+y.a) = n) := by
  unfold mass twoRows at *
  omega

theorem odd_row (n : Nat) (h : n%2=1) (x y : Four) (a : twoRows n x y) :
    2*n + 1 ≤ mass x + mass y := by
  have p := pair_bound x y a
  omega

theorem even_triangle (n : Nat) (h : n%4=2) (x y z : Four)
    (a : twoRows n x y) (b : twoRows n x z) (c : twoRows n y z) :
    3*n + 1 ≤ mass x + mass y + mass z := by
  have p := pair_bound x y a
  have q := pair_bound x z b
  have r := pair_bound y z c
  omega

theorem square_lower (n : Nat) (x y z w : Four) (g : grid n x y z w) :
    4*n + squareFee n ≤ mass x + mass y + mass z + mass w := by
  obtain ⟨a,b,c,d,e,f⟩ := g
  unfold squareFee
  split
  · have p := (pair_bound x y a).1
    have q := (pair_bound z w f).1
    omega
  · split
    · next h =>
      have i := even_triangle n h x y z a b d
      have j := even_triangle n h x y w a c e
      have k := even_triangle n h x z w b c f
      have l := even_triangle n h y z w d e f
      omega
    · have h : n%2=1 := by omega
      have i := odd_row n h x y a
      have j := odd_row n h x z b
      have k := odd_row n h x w c
      have l := odd_row n h y z d
      have m := odd_row n h y w e
      have p := odd_row n h z w f
      omega

set_option maxHeartbeats 1200000 in
theorem square_upper (n : Nat) :
    ∃ x y z w, grid n x y z w ∧ mass x+mass y+mass z+mass w=4*n+squareFee n := by
  let q := n/4
  have D : n = 4*q + n%4 := by unfold q; omega
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h
  · refine ⟨⟨q,q,q,q⟩,⟨q,q,q,q⟩,⟨q,q,q,q⟩,⟨q,q,q,q⟩,?_⟩
    simp [grid,twoRows,mass,squareFee,h]
    repeat' first | apply And.intro | omega
  · refine ⟨⟨q+1,q,q,q⟩,⟨q,q,q+1,q+1⟩,⟨q,q+1,q,q+1⟩,⟨q,q+1,q+1,q⟩,?_⟩
    simp [grid,twoRows,mass,squareFee,h]
    repeat' first | apply And.intro | omega
  · refine ⟨⟨q+1,q,q,q⟩,⟨q,q+1,q+1,q+1⟩,⟨q,q+1,q+1,q+1⟩,⟨q,q+1,q+1,q+1⟩,?_⟩
    simp [grid,twoRows,mass,squareFee,h]
    repeat' first | apply And.intro | omega
  · refine ⟨⟨q,q+1,q+1,q+1⟩,⟨q+1,q+1,q+1,q+1⟩,⟨q+1,q+1,q+1,q+1⟩,⟨q+1,q+1,q+1,q+1⟩,?_⟩
    simp [grid,twoRows,mass,squareFee,h]
    repeat' first | apply And.intro | omega

theorem two_layers_strict :
    4*2+squareFee 2 = 10 ∧ 4*2 < 4*2+squareFee 2 := by decide

end Period
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Period.pair_bound
#print axioms Spectrum.History.Counter.Period.odd_row
#print axioms Spectrum.History.Counter.Period.even_triangle
#print axioms Spectrum.History.Counter.Period.square_lower
#print axioms Spectrum.History.Counter.Period.square_upper
#print axioms Spectrum.History.Counter.Period.two_layers_strict
