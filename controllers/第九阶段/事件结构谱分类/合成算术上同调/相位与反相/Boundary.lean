import Std
namespace Spectrum.History.Counter


namespace Cubic
/-- z = size of the selected T set, d = boundary, b = existence of a
fully unselected edge.  Split-point notation keeps inequalities integral. -/
structure Row where
  p : Int
  s : Int

def Budget (m t : Int) (r : Row) : Int :=
  max (2*r.p - 2*m + t) (r.s-1-t)

def Exact (n m z d b : Int) (r : Row) : Prop :=
  0 ≤ z ∧ z ≤ n ∧ 0 ≤ d ∧ 0 ≤ b ∧ b ≤ 1 ∧
  2*r.p = 2*m+d-z ∧ r.s=z+d+b ∧ (b=0 → d=3*(n-z))

def Valid (n m t a : Int) (r : Row) : Prop :=
  ∃ z d b, Exact n m z d b r ∧
    (0 < z → z < n → a ≤ d + max (z-t) (t-z))

def cut (n t a : Int) := min (min t (n-t-1)) a

theorem from_row {n m t a : Int} {r : Row}
    (h : Valid n m t a r) : cut n t a ≤ Budget m t r := by
  obtain ⟨x,d,b,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,s⟩ := h
  unfold cut Budget
  by_cases k : b = 0
  · have u := h₈ k
    omega
  by_cases p : 0 < x ∧ x < n
  · have u := s p.1 p.2
    omega
  · omega

theorem envelope {n m t a : Int} (tm : 0 < t) (tn : t < n)
    (degree : 2*m=3*n) (S : Row → Prop)
    (all : ∀ r, S r → Valid n m t a r)
    (left : S ⟨m,1⟩) (right : S ⟨n,n⟩)
    (at_t : ∃ r b, S r ∧ Exact n m t a b r) :
    (∀ r, S r → cut n t a ≤ Budget m t r) ∧
      (∃ r, S r ∧ cut n t a = Budget m t r) := by
  have lower : ∀ r, S r → cut n t a ≤ Budget m t r :=
    fun r h => from_row (all r h)
  refine ⟨lower,?_⟩
  obtain ⟨r,b,ok,⟨_,_,_,_,_,_,_,_⟩⟩ := at_t
  have l := lower _ left
  have h := lower _ right
  have mid := lower _ ok
  by_cases w : cut n t a = t
  · exact ⟨_,left,by simp [Budget] at *; omega⟩
  by_cases v : cut n t a = n-t-1
  · exact ⟨_,right,by simp [Budget] at *; omega⟩
  refine ⟨_,ok,?_⟩
  unfold cut at *
  simp only [Budget] at *
  omega

theorem interior {n m x d b : Int} {r : Row} (h : Exact n m x d b r)
    (p : r.p < m) (s : r.s < n) : b=1 ∧ d<x ∧ d<n-x-1 := by
  unfold Exact at h
  omega

theorem linear_gap {n m x d b : Int} {r : Row} (h : Exact n m x d b r)
    (n0 : n ≥ 4) (z : 0 < x) (k : d ≥ 1) :
    2*(n-1)*(r.p-m)+n*(r.s-1)>0 := by
  obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := h
  have g : 0 < (2*n-1)*d + x + n*(b-1) := by
    have a := Int.mul_nonneg (show 0 ≤ 2*n-1 by omega) (show 0 ≤ d-1 by omega)
    have c := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ b by omega)
    grind
  have ident : 2*(n-1)*(r.p-m)+n*(r.s-1)=(2*n-1)*d + x + n*(b-1) := by grind
  rw [ident]
  exact g

theorem activation {t w d e p m : Int}
    (slots : 3*t = 2*e+d) (wait : w=e+d) (price : p=m+t-e) :
    d=2*w-3*t ∧ p=m+w-2*t := by omega

theorem step_bound {d j : Int} (one : 1 ≤ j) (three : j ≤ 3) :
    d+3-2*j ≤ d+1 ∧ d+3-2*j ≥ 0 ↔ d+3 ≥ 2*j := by omega

theorem hard_cap {n m k s p a : Int} (h : n=2*k) (q : a≤k-2)
    (low : cut n k a ≤ max (2*p-2*m+k) (s-1-k)) (limit : s≤k+2) (wide : a>1) :
    2*p ≥ 2*m-k+a := by
  unfold cut at *
  omega


/-- Telescoping an adjacent boundary bound on levels 1 through n-1. -/
theorem transfer (f : Nat → Int) {n : Nat}
    (step : ∀ j, 1 ≤ j → j+1 < n →
        f (j+1) ≤ f j + 1 ∧ f j ≤ f (j+1) + 1)
    (j r : Nat) (base : 1 ≤ j) (last : j+r<n) :
    f (j+r) ≤ f j + r ∧ f j ≤ f (j+r) + r := by
  induction r with
  | zero => simp
  | succ t ih =>
    have h := step (j+t) (by omega) (by omega)
    have w := ih (by omega)
    rw [← Nat.add_assoc]
    omega

/-- Endpoints match the two-sided transform as soon as the bisection
has size at most half minus two. -/
theorem bisection {m k a : Int} (k0 : 0 < k) (regular : 2*m=3*(2*k))
    (small : a ≤ k-2) (S : Row → Prop)
    (all : ∀ r, S r → Valid (2*k) m k a r)
    (left : S ⟨m,1⟩) (right : S ⟨2*k,2*k⟩)
    (best : ∃ r b, S r ∧ Exact (2*k) m k a b r)
    (w : Int) :
    (∃ r, S r ∧ 2*r.p ≤ 2*m+w-k ∧ r.s ≤ k+w+1) ↔ a ≤ w := by
  obtain ⟨lo,⟨r,ok,eq⟩⟩ := envelope k0 (by omega) regular S all left right best
  have e : cut (2*k) k a = a := by unfold cut; omega
  rw [e] at eq
  constructor
  · rintro ⟨z,g,v,t⟩
    have c := lo z g
    rw [e] at c
    unfold Budget at c
    omega
  · intro ub
    refine ⟨r,ok,?_⟩
    unfold Budget at eq
    omega

/-- The three possible charges in the two small examples. -/
theorem equal_weight (i j : Nat) :
    min (10*i+10*j) (min (13*i+7*j) (15*i+j)) =
    min (10*i+10*j) (15*i+j) := by omega

theorem no_exposure (i j : Nat) (nz : 0 < i+j) :
    min (10*i+10*j) (15*i+j) < 13*i+7*j := by omega

theorem asymptotic (n m q p h r : Int) (n0 : n ≥ 2)
    (hi : 2*p ≤ 2*q*m-n*h) (rem₁ : r<n-1) :
    2*(n-1)*(p-q*m)+n*((n-1)*h+r) < n*(n-1) := by
  have a := Int.mul_nonneg (show 0≤n-1 by omega) (show 0≤2*q*m-n*h-2*p by omega)
  have b := Int.mul_pos (show 0<n by omega) (show 0<n-1-r by omega)
  have id : n*(n-1)-(2*(n-1)*(p-q*m)+n*((n-1)*h+r)) =
      (n-1)*(2*q*m-n*h-2*p)+n*(n-1-r) := by grind
  omega

end Cubic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Cubic.from_row
#print axioms Spectrum.History.Counter.Cubic.envelope
#print axioms Spectrum.History.Counter.Cubic.interior
#print axioms Spectrum.History.Counter.Cubic.linear_gap
#print axioms Spectrum.History.Counter.Cubic.activation
#print axioms Spectrum.History.Counter.Cubic.step_bound
#print axioms Spectrum.History.Counter.Cubic.hard_cap
#print axioms Spectrum.History.Counter.Cubic.transfer
#print axioms Spectrum.History.Counter.Cubic.bisection
#print axioms Spectrum.History.Counter.Cubic.equal_weight
#print axioms Spectrum.History.Counter.Cubic.no_exposure
#print axioms Spectrum.History.Counter.Cubic.asymptotic
