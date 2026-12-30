import Std
namespace Spectrum.History.Counter
namespace Period
variable {X Y : Type}

abbrev Vec (X : Type) := X → Int
def unitV (X : Type) : Vec X := fun _ => 1

/-- Integer span of columns, allowing negative coefficients. -/
inductive Span (C : Vec X → Prop) : Vec X → Prop where
  | col (x) : C x → Span C x
  | add {x y} : Span C x → Span C y → Span C (fun i => x i + y i)
  | scale (a : Int) {x} : Span C x → Span C (fun i => a * x i)
  | zero : Span C (fun _ => 0)

def rect (x : Vec X) (y : Vec Y) : Vec (X × Y) :=
  fun i => x i.1 * y i.2
def boxes (C : Vec X → Prop) (D : Vec Y → Prop) (z : Vec (X × Y)) :=
  ∃ x y, C x ∧ D y ∧ z = rect x y

theorem box_col {C : Vec X → Prop} {D : Vec Y → Prop} {x : Vec X} {y : Vec Y}
    (a : C x) (b : Span D y) : Span (boxes C D) (rect x y) := by
  induction b with
  | col y hy => exact .col _ ⟨x,y,a,hy,rfl⟩
  | add _ _ i j => unfold rect; simpa only [rect, Int.mul_add] using Span.add i j
  | scale k _ i => unfold rect; simpa only [rect, Int.mul_left_comm] using Span.scale k i
  | zero => unfold rect; simp only [Int.mul_zero]; exact .zero

theorem box_span {C : Vec X → Prop} {D : Vec Y → Prop} {x : Vec X} {y : Vec Y}
    (a : Span C x) (b : Span D y) : Span (boxes C D) (rect x y) := by
  induction a with
  | col x hx => exact box_col hx b
  | add _ _ i j => unfold rect; simpa only [rect, Int.add_mul] using Span.add i j
  | scale k _ i => unfold rect; simpa only [rect, Int.mul_assoc] using Span.scale k i
  | zero => unfold rect; simp only [Int.zero_mul]; exact .zero

/-- A signed lift, together with an integral separating linear form.
The integer value at the all-ones mark need not be a unit. -/
structure Cert (C : Vec X → Prop) where
  g : Nat
  gp : 0 < g
  upper : Span C (fun _ => (g : Int))
  f : Vec X → Int
  add : ∀ x y, f (fun i => x i + y i) = f x + f y
  smul : ∀ (a : Int) x, f (fun i => a * x i) = a * f x
  nonzero : f (unitV X) ≠ 0
  test : ∀ x, C x → (g : Int) * f (unitV X) ∣ f x

variable {C : Vec X → Prop} {D : Vec Y → Prop}

theorem detects (a : Cert C) {x : Vec X} (h : Span C x) :
    (a.g : Int) * a.f (unitV X) ∣ a.f x := by
  induction h with
  | col p c => exact a.test p c
  | add _ _ i j => rw [a.add]; exact Int.dvd_add i j
  | scale k _ i =>
    rw [a.smul]
    obtain ⟨v,hv⟩ := i
    exact ⟨k*v, by rw [hv, Int.mul_left_comm]⟩
  | zero =>
    have z := a.smul 0 (unitV X)
    simp only [Int.zero_mul] at z
    rw [z]
    exact Int.dvd_zero _

theorem mark_iff (a : Cert C) (b : Nat) :
    Span C (fun _ => (b : Int)) ↔ a.g ∣ b := by
  constructor
  · intro h
    have z := a.smul (b : Int) (unitV X)
    simp only [unitV,Int.mul_one] at z
    have t := detects a h
    rw [z, Int.mul_comm (a.g : Int), Int.mul_comm (b : Int)] at t
    exact Int.ofNat_dvd.mp (Int.dvd_of_mul_dvd_mul_left a.nonzero t)
  · rintro ⟨k,rfl⟩
    simpa only [Int.natCast_mul, Int.mul_comm] using Span.scale (k : Int) a.upper

def bothForms (a : Cert C) (b : Cert D) (z : Vec (X × Y)) :=
  a.f (fun i => b.f (fun j => z (i,j)))

theorem form_product (a : Cert C) (b : Cert D) (x : Vec X) (y : Vec Y) :
    bothForms a b (rect x y) = a.f x * b.f y := by
  have h : (fun i => b.f (fun j => x i * y j)) = (fun i => b.f y * x i) := by
    funext i
    rw [b.smul,Int.mul_comm]
  unfold bothForms rect
  rw [h,a.smul,Int.mul_comm]

theorem form_one (a : Cert C) (b : Cert D) :
    bothForms a b (unitV _) = a.f (unitV X) * b.f (unitV Y) := by
  have H := form_product a b (unitV X) (unitV Y)
  unfold rect at H
  simp only [Int.mul_one,unitV] at H
  exact H

def productCert (a : Cert C) (b : Cert D) : Cert (boxes C D) where
  g := a.g*b.g
  gp := Nat.mul_pos a.gp b.gp
  upper := by
    have z := box_span a.upper b.upper
    simp only [Int.natCast_mul]
    exact z
  f := bothForms a b
  add := by
    intro x y
    unfold bothForms
    simp only [b.add,a.add]
  smul := by
    intro c x
    unfold bothForms
    simp only [b.smul,a.smul]
  nonzero := by rw [form_one]; exact Int.mul_ne_zero a.nonzero b.nonzero
  test := by
    rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [form_product,form_one,Int.natCast_mul]
    have h := Int.mul_dvd_mul (a.test x hx) (b.test y hy)
    rw [Int.mul_assoc,Int.mul_left_comm (b.g : Int), ← Int.mul_assoc]
    exact h

theorem product_order (a : Cert C) (b : Cert D) (t : Nat) :
    Span (boxes C D) (fun _ => (t : Int)) ↔ a.g * b.g ∣ t :=
  mark_iff (productCert a b) t

theorem cancel_auxiliary (a b c : Nat) (hc : 0 < c) (h : a*c ∣ b*c) :
    a ∣ b := Nat.dvd_of_mul_dvd_mul_right hc h

end Period
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Period.box_col
#print axioms Spectrum.History.Counter.Period.box_span
#print axioms Spectrum.History.Counter.Period.detects
#print axioms Spectrum.History.Counter.Period.mark_iff
#print axioms Spectrum.History.Counter.Period.form_product
#print axioms Spectrum.History.Counter.Period.form_one
#print axioms Spectrum.History.Counter.Period.product_order
#print axioms Spectrum.History.Counter.Period.cancel_auxiliary
