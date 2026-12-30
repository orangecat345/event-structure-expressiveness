import FrozenColor
namespace Spectrum.History.Counter

namespace TwoCover
variable {X Y Q I : Type}

def Face (R : X → Y → Q → Prop) (H : X → Prop) : Prop :=
  ∃ y q, ∀ x, H x → R x y q

def Fiber (R : X → Y → Q → Prop) (H : X → Prop) (y : Y) (q : Q) : Prop :=
  ∀ x, H x → R x y q

theorem move {R : X → Y → Q → Prop} {H : X → Prop}
    (complete : Acts R) (live : Face R H) (y : Y) : ∃ q, Fiber R H y q := by
  obtain ⟨z,s,h⟩ := live
  obtain ⟨f,g⟩ := complete z y
  exact ⟨f s,fun x a => g x s (h x a)⟩

theorem inherits {R : X → Y → Q → Prop} {H : X → Prop}
    {y z : Y} {f : Q → Q} (step : ∀ x q, R x y q → R x z (f q))
    {q} (live : Fiber R H y q) : Fiber R H z (f q) :=
  fun x a => step x q (live x a)

theorem restricted {R : X → Y → Q → Prop} {H : X → Prop}
    (w : WidthTwo R) (some : ∃ x, H x) (y : Y) (a b c : Q)
    (ha : Fiber R H y a) (hb : Fiber R H y b) (hc : Fiber R H y c) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨x,u⟩ := some
  exact w x y a b c (ha x u) (hb x u) (hc x u)

/-- A family of pairwise incomparable maximal sections requires
    distinct labels at a fixed exterior point, even with diagonal codes. -/
theorem disjoint_at {R : X → Y → Q → Prop} {H : I → X → Prop}
    (different : ∀ i j, Face R (fun x => H i x ∨ H j x) → i = j)
    {i j y q} (u : Fiber R (H i) y q) (v : Fiber R (H j) y q) : i = j :=
  different i j ⟨y,q,fun x e => e.elim (u x) (v x)⟩

theorem separated {R : X → Y → Q → Prop} {H K : X → Prop}
    {a b : X} (ha : H a) (hb : K b)
    (bad : ∀ y z q, R a y q → R b z q → False) {y z q}
    (u : Fiber R H y q) (v : Fiber R K z q) : False := bad y z q (u a ha) (v b hb)

/-- Simulate one exterior action and a return, followed by the same path. -/
def Image (R : I → X → Y → Q → Prop) (x : X) (f : Q → Q)
    (i : I) (y : Y) (q : Q) : Prop := ∃ p, R i x y p ∧ f p = q

theorem image_disjoint {R : I → X → Y → Q → Prop} {u v : X} {f : Q → Q}
    (sep : ∀ i j y q, R i v y q → R j v y q → i = j)
    (path : ∀ i y q, R i u y q → R i v y (f q))
    {i j y q} (a : Image R u f i y q) (b : Image R u f j y q) : i = j := by
  obtain ⟨s,h,rfl⟩ := a
  obtain ⟨t,k,e⟩ := b
  exact sep i j y (f s) (path i y s h) (e ▸ path j y t k)

theorem image_step {R : I → X → Y → Q → Prop} {u v : X} {f g d : Q → Q}
    (path : ∀ i y q, R i u y q → R i v y (f q))
    (back : ∀ i y q, R i v y q → R i u y (g q))
    {y z : Y} (step : ∀ i q, R i v y q → R i v z (d q))
    {i q} (h : Image R u f i y q) : Image R u f i z (f (g (d q))) := by
  obtain ⟨s,a,rfl⟩ := h
  exact ⟨_,back i z _ (step i _ (path i y s a)),rfl⟩

theorem tagged_price (b : Nat → Nat) (m : Nat) (base : m ≤ b 0)
    (step : ∀ k, 50*b k ≤ b (k+1)) (n : Nat) : 50^n*m ≤ b n := by
  induction n with
  | zero => simpa using base
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (50^k),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (step k)

theorem singleton {R : X → Y → Q → Prop} {K : Y → Prop} (x : X)
    (full : Acts (fun y x => R x y)) :
    Face (fun y x => R x y) K ↔ ∃ q, ∀ y, K y → R x y q := by
  exact ⟨fun h => move full h x,fun ⟨q,H⟩ => ⟨x,q,H⟩⟩

end TwoCover
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.TwoCover.move
#print axioms Spectrum.History.Counter.TwoCover.inherits
#print axioms Spectrum.History.Counter.TwoCover.restricted
#print axioms Spectrum.History.Counter.TwoCover.disjoint_at
#print axioms Spectrum.History.Counter.TwoCover.separated
#print axioms Spectrum.History.Counter.TwoCover.image_disjoint
#print axioms Spectrum.History.Counter.TwoCover.image_step
#print axioms Spectrum.History.Counter.TwoCover.tagged_price
#print axioms Spectrum.History.Counter.TwoCover.singleton
