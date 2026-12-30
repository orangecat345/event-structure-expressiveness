import Carry
namespace Spectrum.History.Counter

namespace Face
set_option maxHeartbeats 700000
variable {A : Type}

def rot (k : Nat) (l : List A) : List A := l.drop k ++ l.take k

/-- The rotation of the chosen prefix is invertible for the whole chart. -/
theorem unrot {k : Nat} (l : List A) :
    rot (l.length-k) (rot k l) = l := by
  unfold rot
  rw [← List.length_drop (l:=l) (i:=k)]
  simp

theorem prefixes {l : List A} {i k : Nat} (hi : i ≤ l.length) (h : k ≤ i) :
    (rot k l).take (i-k) = (l.take i).drop k := by
  unfold rot
  rw [List.take_append_of_le_length (by simp;omega), List.drop_take]

/-- Move both entries of a chart edge down by all common identities on
    one axis. The named suffix is identical on its two sides. -/
theorem transport {l : List A} {i j k : Nat} (hi : i ≤ l.length) (hj : j ≤ l.length)
    (si : k ≤ i) (sj : k ≤ j) :
    (rot k l).take (i-k) = (l.take i).drop k ∧
    (rot k l).take (j-k) = (l.take j).drop k ∧
    (l.take i).take k = (l.take j).take k := by
  refine ⟨prefixes hi si, prefixes hj sj,?_⟩
  simp only [List.take_take,Nat.min_eq_left si,Nat.min_eq_left sj]

/-- Compressing the high face to the opposite face preserves the origin
    of an edge: the deleted height can be recovered by subtraction. -/
theorem projection {A i j u v x y s t m n : Nat} (hi : i ≤ A) (hj : j ≤ A)
    (h : (u,v,A-i,s,t) = (x,y,A-j,m,n)) :
    (i,u,v,s,t) = (j,x,y,m,n) := by
  simp only [Prod.mk.injEq] at *
  omega

theorem upper_ideal {s t x y p q : Nat}
    (hu : s ≤ p+1) (hv : t ≤ q+1) (hp : p<x) (hq : q<y) :
    s ≤ x ∧ t ≤ y ∧ (x=s → y=t → p+1=s ∧ q+1=t) := by omega

/-- A rectangle with k+1 columns has demand (k+1)r minus at most d.
    All but its corner are transported into k rows of capacity r.
    Off-face corner mass is transported into the center, capacity p. -/
theorem rectangle {r k d rest cap off p edge : Nat}
    (cols : (k+1)*r ≤ d+rest+off+edge)
    (move : rest ≤ cap) (rows : cap ≤ k*r) (center : off ≤ p) :
    r ≤ d+p+edge := by
  rw [Nat.add_mul,Nat.one_mul] at cols
  omega

/-- Two adjacent identifications cannot coexist in one code. -/
theorem crossing {a b : Nat} (ha : a≥2) (hb : b≥2) :
    Carry.Two (0>a) (1>0) (2>1) ∧
    Carry.Two (a>a-1) (0>b) (1>0) ∧
    ¬ Carry.Two (0>a-1) (1>b) (2>0) := by
  unfold Carry.Two
  omega

/-- All cardinalities may be scaled by the number of charts, no division.
    baseline is the packing price already multiplied by the tag mass r. -/
theorem half_step {N baseline r a b c p q s i₁ i₂ j₁ j₂ k₁ k₂ : Nat}
    (price : baseline+a+b+c ≤ N) (center : p+q+s ≤ r)
    (A₁ : r ≤ a+p+i₁) (A₂ : r ≤ a+p+i₂)
    (B₁ : r ≤ b+q+j₁) (B₂ : r ≤ b+q+j₂)
    (C₁ : r ≤ c+s+k₁) (C₂ : r ≤ c+s+k₂)
    (ab : i₁+j₂ ≤ r) (bc : j₁+k₂ ≤ r) (ca : k₁+i₂ ≤ r) :
    2*baseline+r ≤ 2*N := by omega

/-- When pairwise distinguishable rows use all codes, none can split. -/
theorem rigid {X S : Type} (C : X → S → Prop) (f : X → S)
    (choose : ∀ x, C x (f x)) (surj : ∀ s, ∃ x, f x = s)
    (disjoint : ∀ x y s, C x s → C y s → x=y)
    {x : X} {s : S} (h : C x s) : s=f x := by
  obtain ⟨y,e⟩ := surj s
  subst s
  rw [disjoint x y _ h (choose y)]

theorem no_equality {N L m : Nat} (positive : 0<m) (exact : N=L)
    (flat : N=L → 2*(L*m)+m ≤ 2*(N*m)) : False := by
  specialize flat exact
  subst N
  omega
end Face
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Face.unrot
#print axioms Spectrum.History.Counter.Face.prefixes
#print axioms Spectrum.History.Counter.Face.transport
#print axioms Spectrum.History.Counter.Face.projection
#print axioms Spectrum.History.Counter.Face.upper_ideal
#print axioms Spectrum.History.Counter.Face.rectangle
#print axioms Spectrum.History.Counter.Face.crossing
#print axioms Spectrum.History.Counter.Face.half_step
#print axioms Spectrum.History.Counter.Face.rigid
#print axioms Spectrum.History.Counter.Face.no_equality
