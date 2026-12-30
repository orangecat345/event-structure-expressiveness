import Std
namespace Spectrum.History.Counter

namespace Price

structure Mark where
  z : Int
  u : Int
  h : Int
  p : Int

def spare (n : Int) : Mark := ⟨n,n,0,100*n⟩
def dense (c r h : Int) : Mark := ⟨c-2*r+h, c+r-h, h, 100*(c+4)+1⟩

def Val (x : Mark) (i j k t : Int) : Int :=
  x.z*i + x.u*j + x.h*k - x.p*t

def Good (x : Mark) : Prop := ∀ i j k t,
  0 ≤ Val (spare 1) i j k t →
  0 ≤ Val (dense 48 5 0) i j k t →
  0 ≤ Val (dense 48 5 5) i j k t →
  0 ≤ Val (dense 48 15 0) i j k t →
  0 ≤ Val (dense 48 15 15) i j k t →
  0 ≤ Val x i j k t

theorem free_good {n : Int} (g : n ≥ 0) : Good (spare n) := by
  intro i j k t h _ _ _ _
  have p := Int.mul_nonneg g h
  unfold Val spare at *
  grind

theorem wide_good {c r h : Int} (c0 : c ≥ 48) (r0 : r ≥ 5)
    (r1 : r ≤ 15) (h0 : h ≥ 0) (h1 : h ≤ r) : Good (dense c r h) := by
  intro i j k t s a b d e
  have w : 0 ≤ 10*r*Val (dense c r h) i j k t := by
    have f : 10*r*Val (dense c r h) i j k t =
        (15-r)*(r-h)*Val (dense 48 5 0) i j k t +
        (15-r)*h*Val (dense 48 5 5) i j k t +
        (r-5)*(r-h)*Val (dense 48 15 0) i j k t +
        (r-5)*h*Val (dense 48 15 15) i j k t +
        10*r*(c-48)*Val (spare 1) i j k t := by
      unfold Val dense spare
      grind
    rw [f]
    have u : 0 ≤ r-h := by omega
    have y : 0 ≤ 15-r := by omega
    have v : 0 ≤ r-5 := by omega
    have w₁ := Int.mul_nonneg (Int.mul_nonneg y u) a
    have w₂ := Int.mul_nonneg (Int.mul_nonneg y h0) b
    have w₃ := Int.mul_nonneg (Int.mul_nonneg v u) d
    have w₄ := Int.mul_nonneg (Int.mul_nonneg v h0) e
    have w₅ := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 10*r by omega)
      (show 0 ≤ c-48 by omega)) s
    omega
  apply Classical.byContradiction
  intro bad
  have z := Int.mul_neg_of_pos_of_neg (show 0 < 10*r by omega)
    (show Val (dense c r h) i j k t < 0 by omega)
  omega

def pair (x y : Mark) : Int :=
  2*x.u*y.u + x.z*y.u + x.u*y.z + 2*x.z*y.z

/-- Six times the average lower bound minus the scaled target. -/
def score (x y w : Mark) : Int :=
  1000000 * (6*x.u*y.u*w.u + x.h*pair y w + y.h*pair x w + w.h*pair x y)
    - 6*x.p*y.p*w.p

theorem rotate (x y w : Mark) : score x y w = score y w x := by
  unfold score pair
  grind

theorem spread {x y w : Mark} (hx : Good x)
    (s : 0 ≤ score (spare 1) y w)
    (a : 0 ≤ score (dense 48 5 0) y w)
    (b : 0 ≤ score (dense 48 5 5) y w)
    (d : 0 ≤ score (dense 48 15 0) y w)
    (e : 0 ≤ score (dense 48 15 15) y w) : 0 ≤ score x y w := by
  have eq : ∀ v, score v y w = Val v
      (1000000*(y.h*(w.u+2*w.z)+w.h*(y.u+2*y.z)))
      (1000000*(6*y.u*w.u+y.h*(2*w.u+w.z)+w.h*(2*y.u+y.z)))
      (1000000*pair y w) (6*y.p*w.p) := by
    intro v
    unfold score pair Val
    grind
  simp only [eq] at *
  exact hx _ _ _ _ s a b d e

def corner : Fin 5 → Mark
  | 0 => spare 1
  | 1 => dense 48 5 0
  | 2 => dense 48 5 5
  | 3 => dense 48 15 0
  | _ => dense 48 15 15

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem vertices : ∀ i j k, 0 ≤ score (corner i) (corner j) (corner k) := by
  decide +kernel

theorem combine {x y w : Mark} (hx : Good x) (hy : Good y) (hw : Good w) :
    0 ≤ score x y w := by
  have first : ∀ i j, 0 ≤ score (corner i) (corner j) x := by
    intro i j
    rw [rotate, rotate]
    exact spread hx (vertices 0 i j) (vertices 1 i j) (vertices 2 i j)
      (vertices 3 i j) (vertices 4 i j)
  have second : ∀ j, 0 ≤ score (corner j) x y := by
    intro j
    rw [rotate, rotate]
    exact spread hy (first 0 j) (first 1 j) (first 2 j) (first 3 j) (first 4 j)
  rw [rotate, rotate]
  exact spread hw (second 0) (second 1) (second 2) (second 3) (second 4)

end Price
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Price.free_good
#print axioms Spectrum.History.Counter.Price.wide_good
#print axioms Spectrum.History.Counter.Price.vertices
#print axioms Spectrum.History.Counter.Price.combine
