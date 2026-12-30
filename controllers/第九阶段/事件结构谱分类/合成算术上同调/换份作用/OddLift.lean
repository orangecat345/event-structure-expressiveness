import Std
namespace Spectrum.History.Counter

namespace OddLift
variable {G I : Type}
structure Frame (G I : Type) where
  op : G → G → G
  p : G → I → I
  s : G → I → Int
  assoc : ∀ g h k, op (op g h) k = op g (op h k)
  onto : ∀ g k, ∃ h, op g h = k
  indices : ∀ g h i, p (op g h) i = p h (p g i)
  mul : ∀ g h i, s (op g h) i = s g i * s h (p g i)
  sign : ∀ g i, s g i = 1 ∨ s g i = -1

def diff (F : Frame G I) (b : G → I → Int) (g h : G) (i : I) : Int :=
  b g i + F.s g i * b h (F.p g i) - b (F.op g h) i

def second (F : Frame G I) (c : G → G → I → Int) (g h k : G) (i : I) : Int :=
  F.s g i * c h k (F.p g i) - c (F.op g h) k i +
    c g (F.op h k) i - c g h i

variable (F : Frame G I)
theorem cocycle {m : Int} (mp : m ≠ 0) (b : G → I → Int)
    (c : G → G → I → Int) (given : ∀ g h i, diff F b g h i = m*c g h i)
    (g h k : G) (i : I) : second F c g h k i = 0 := by
  have t : second F (diff F b) g h k i = 0 := by
    simp only [second, diff, F.indices, F.mul, F.assoc]
    grind
  have a : m * second F c g h k i = 0 := by
    simp only [second, given] at t ⊢
    grind
  exact (Int.mul_eq_zero.mp a).resolve_left mp

def Ends (b : G → I → Int) (l u : I → Int) : Prop :=
  (∀ i, (∃ g, b g i = l i) ∧ (∃ g, b g i = u i)) ∧
  ∀ g i, l i ≤ b g i ∧ b g i ≤ u i

/-- The sum of coordinatewise extrema is twice an affine fixed point.
The min and max can occur at unrelated group elements. -/
theorem center (b : G → I → Int) (z : ∀ g h i, diff F b g h i = 0)
    (l u : I → Int) (e : Ends b l u) (g : G) (i : I) :
    l i + u i = 2*b g i + F.s g i*(l (F.p g i)+u (F.p g i)) := by
  obtain ⟨⟨h,a⟩,⟨k,d⟩⟩ := e.1 (F.p g i)
  obtain ⟨⟨x,f⟩,⟨y,r⟩⟩ := e.1 i
  obtain ⟨v,hv⟩ := F.onto g x
  obtain ⟨w,hw⟩ := F.onto g y
  have le := e.2 (F.op g h) i
  have ge := e.2 (F.op g k) i
  have vl := e.2 v (F.p g i)
  have wu := e.2 w (F.p g i)
  have h₁ := z g h i
  have h₂ := z g k i
  have h₃ := z g v i
  have h₄ := z g w i
  rcases F.sign g i with s|s <;>
    simp only [diff, hv, hw, a, d, f, r, s, Int.one_mul, Int.neg_mul] at h₁ h₂ h₃ h₄ ⊢ <;>
    omega

def Trivial (F : Frame G I) (c : G → G → I → Int) : Prop :=
  ∃ a : G → I → Int, ∀ g h i, diff F a g h i = c g h i
def Fixed (F : Frame G I) (b : G → I → Int) (m : Int) : Prop :=
  ∃ v : I → Int, ∃ a : G → I → Int, ∀ g i,
    b g i + F.s g i*v (F.p g i) - v i = m*a g i

theorem descent {m : Int} (mp : m ≠ 0) (b : G → I → Int)
    (c : G → G → I → Int) (lift : ∀ g h i, diff F b g h i = m*c g h i)
    (a : Fixed F b m) : Trivial F c := by
  obtain ⟨v,f,h⟩ := a
  refine ⟨f, ?_⟩
  intro g t i
  have l := h g i
  have r := h t (F.p g i)
  have p := h (F.op g t) i
  have k := lift g t i
  have eq : m*(diff F f g t i - c g t i) = 0 := by
    simp only [diff, F.indices, F.mul] at k p ⊢
    grind
  have hh := (Int.mul_eq_zero.mp eq).resolve_left mp
  omega

/-- Extrema exist automatically for finite nonempty groups. -/
theorem iff_fixed (m a : Int) (odd : m=2*a+1)
    (finite : ∀ f : G → I → Int, ∃ l u, Ends f l u)
    (b : G → I → Int) (c : G → G → I → Int)
    (lift : ∀ g h i, diff F b g h i = m*c g h i) :
    Trivial F c ↔ Fixed F b m := by
  refine ⟨?_, descent F (by omega) b c lift⟩
  rintro ⟨f,h⟩
  let y := fun g i => b g i - m*f g i
  have z : ∀ g t i, diff F y g t i = 0 := by
    intro g t i
    have t₁ := lift g t i
    have t₂ := h g t i
    simp only [diff,y] at t₁ t₂ ⊢
    grind
  obtain ⟨l,u,e⟩ := finite y
  refine ⟨fun i => -a*(l i+u i), fun g i => f g i + y g i, ?_⟩
  intro g i
  have w := center F y z l u e g i
  simp only [y] at w ⊢
  grind

theorem ends_list (f : G → Int) (g : G) (xs : List G) :
    ∃ a b : G, ∀ x, x ∈ g::xs → f a ≤ f x ∧ f x ≤ f b := by
  induction xs generalizing g with
  | nil =>
    exact ⟨g,g, by simp⟩
  | cons h t ih =>
    obtain ⟨a,b,r⟩ := ih h
    refine ⟨if f g < f a then g else a, if f b < f g then g else b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|tail
    · subst x
      split <;> split <;> omega
    · have s := r x tail
      split <;> split <;> omega

theorem bounded (g : G) (xs : List G) (all : ∀ x, x ∈ g::xs)
    (f : G → I → Int) : ∃ l u, Ends f l u := by
  classical
  have ex := fun i => ends_list (fun h => f h i) g xs
  let a := fun i => Classical.choose (ex i)
  have t : ∀ i, ∃ b, ∀ x, x ∈ g::xs → f (a i) i ≤ f x i ∧ f x i ≤ f b i :=
    fun i => Classical.choose_spec (ex i)
  let b := fun i => Classical.choose (t i)
  refine ⟨fun i => f (a i) i,fun i => f (b i) i,
    fun i => ⟨⟨a i,rfl⟩,⟨b i,rfl⟩⟩,?_⟩
  exact fun x i => Classical.choose_spec (t i) x (all x)

theorem finite_odd (m a : Int) (odd : m = 2*a + 1)
    (g : G) (xs : List G) (all : ∀ x, x ∈ g::xs)
    (b : G → I → Int) (c : G → G → I → Int)
    (lift : ∀ g h i, diff F b g h i = m*c g h i) :
    Trivial F c ↔ Fixed F b m :=
  iff_fixed F m a odd (bounded g xs all) b c lift

theorem even_counter (v a : Int) : 1 + (-1)*v - v ≠ 2*a := by omega

end OddLift
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.OddLift.cocycle
#print axioms Spectrum.History.Counter.OddLift.center
#print axioms Spectrum.History.Counter.OddLift.descent
#print axioms Spectrum.History.Counter.OddLift.iff_fixed
#print axioms Spectrum.History.Counter.OddLift.bounded
#print axioms Spectrum.History.Counter.OddLift.finite_odd
#print axioms Spectrum.History.Counter.OddLift.even_counter
