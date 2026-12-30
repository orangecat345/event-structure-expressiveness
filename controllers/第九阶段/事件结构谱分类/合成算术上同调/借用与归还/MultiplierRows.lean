import Std
namespace Spectrum.History.Counter
namespace Catalytic

variable {X Y I J : Type}

structure Form (X : Type) where
  run : (X → Rat) → Rat
  add : ∀ f g, run (fun x => f x + g x) = run f + run g
  mul : ∀ n f, run (fun x => n * f x) = n * run f

def tensor (p : Form X) (q : Form Y) : Form (X × Y) where
  run f := p.run (fun x => q.run (fun y => f (x,y)))
  add f g := by
    simp only [q.add, p.add]
  mul n f := by
    simp only [q.mul, p.mul]

def rectangle (f : X → Rat) (g : Y → Rat) (a : X × Y) : Rat := f a.1 * g a.2

theorem rectangleValue (p : Form X) (q : Form Y) (f : X → Rat) (g : Y → Rat) :
    (tensor p q).run (rectangle f g) = p.run f * q.run g := by
  simp only [tensor,rectangle,q.mul]
  have t : (fun x => f x * q.run g) = fun x => q.run g * f x := by
    funext x
    exact Rat.mul_comm _ _
  rw [t]
  rw [p.mul,Rat.mul_comm]

theorem constEval (p : Form X) (r : Rat) :
    p.run (fun _ => r) = r * p.run (fun _ => 1) := by
  simpa using p.mul r (fun _ => 1)

def columns (A : I → X → Rat) (B : J → Y → Rat) (ij : I × J) :=
    rectangle (A ij.1) (B ij.2)

structure Separator (A : I → X → Rat) (i : I) (m : Rat) (p : Form X) : Prop where
  total : p.run (fun _ => 1) = 1
  nonnegative : ∀ j, 0 ≤ p.run (A j)
  target : m ≤ p.run (A i)

variable {A : I → X → Rat} {B : J → Y → Rat} {i : I} {j : J}
         {m n r : Rat} {p : Form X} {q : Form Y}

theorem separatorProduct (a : Separator A i m p) (b : Separator B j n q) (pos : 0 ≤ m) :
    Separator (columns A B) (i,j) (m*n) (tensor p q) := by
  constructor
  · have h := rectangleValue p q (fun _ => 1) (fun _ => 1)
    have e : rectangle (fun _ : X => 1) (fun _ : Y => 1) = fun _ => 1 := by
      funext xy
      simp [rectangle]
    simpa [e,a.total,b.total] using h
  · intro t
    rw [columns,rectangleValue]
    exact Rat.mul_nonneg (a.nonnegative t.1) (b.nonnegative t.2)
  · simp only [columns,rectangleValue]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b.target pos)
      (Rat.mul_le_mul_of_nonneg_right a.target (b.nonnegative j))

def totalAt (A : I → X → Rat) (s : List I) (x : X) := (s.map (fun i => A i x)).sum

theorem consTotal (A : I → X → Rat) (s : List I) (i : I) (p : Form X) :
    p.run (totalAt A (i::s)) = p.run (A i) + p.run (totalAt A s) := by
  have e : totalAt A (i::s) = fun x => A i x + totalAt A s x := by
    funext x
    simp [totalAt]
  rw [e,p.add]

theorem sumPositive (a : Separator A i m p) (s : List I) :
    0 ≤ p.run (totalAt A s) := by
  induction s with
  | nil =>
    have h : totalAt A [] = fun _ => 0 := by funext x; simp [totalAt]
    rw [h,constEval,Rat.zero_mul]
    exact Rat.le_refl
  | cons y s ih =>
    rw [consTotal]
    exact Rat.add_nonneg (a.nonnegative y) ih

theorem withColumn (a : Separator A i m p) (s : List I) (t : i ∈ s) :
    m ≤ p.run (totalAt A s) := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    rw [consTotal]
    rcases List.mem_cons.mp t with rfl|u
    · have h := a.target
      have g := sumPositive a s
      apply Rat.le_trans h
      simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := p.run (A i))).mpr g
    · have g := a.nonnegative y
      apply Rat.le_trans (ih u)
      simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := p.run (totalAt A s))).mpr g

theorem orderLower (a : Separator A i m p) (s : List I) (t : i ∈ s)
    (exactCount : ∀ x, totalAt A s x = r) : m ≤ r := by
  have u := withColumn a s t
  have e : totalAt A s = fun _ => r := funext exactCount
  rwa [e,constEval,a.total,Rat.mul_one] at u

theorem mixedLower (left : ∀ u, ∃ p, Separator A u m p)
    (right : ∀ v, ∃ q, Separator B v n q) (pos : 0 ≤ m)
    (s : List (I × J)) (t : (i,j) ∈ s)
    (exactCount : ∀ xy, totalAt (columns A B) s xy = r) : m*n ≤ r := by
  obtain ⟨p,e⟩ := left i
  obtain ⟨q,d⟩ := right j
  exact orderLower (separatorProduct e d pos) s t exactCount

end Catalytic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Catalytic.rectangleValue
#print axioms Spectrum.History.Counter.Catalytic.constEval
#print axioms Spectrum.History.Counter.Catalytic.separatorProduct
#print axioms Spectrum.History.Counter.Catalytic.consTotal
#print axioms Spectrum.History.Counter.Catalytic.sumPositive
#print axioms Spectrum.History.Counter.Catalytic.withColumn
#print axioms Spectrum.History.Counter.Catalytic.orderLower
#print axioms Spectrum.History.Counter.Catalytic.mixedLower
