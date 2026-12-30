import EventualPeriod
namespace Spectrum.History.Counter
namespace Period

variable {I V Y : Type}

/-- I indexes zero reduced cost columns. Y contains the legal nonnegative
choices on the other columns. Prices are scaled to whole numbers.
We specify the two minima by witnesses and universal inequalities. -/
structure Charges (I V Y : Type) where
  names : List I
  complete : ∀ i, i ∈ names
  A : (I → Int) → V → Int
  add : ∀ z w v, A (fun i => z i + w i) v = A z v + A w v
  scale : ∀ (c : Int) z v, A (fun i => c * z i) v = c * A z v
  B : Y → V → Int
  weight : Y → Nat
  empty : Y
  cheap : weight empty = 0
  nofree : ∀ y, weight y = 0 → ∀ v, B y v = 0
  g : Nat
  gp : 0 < g
  order : ∀ b : Nat, (∃ z, ∀ v, A z v = (b : Int)) ↔ g ∣ b
  q : Nat
  qp : 0 < q
  H : I → Int
  pos : ∀ i, 1 ≤ H i
  fill : ∀ v, A H v = (q : Int)
  loss : Nat → Nat
  attained : ∀ b : Nat, ∃ z y, (∀ i, 0 ≤ z i) ∧
    (∀ v, A z v + B y v = (b : Int)) ∧ loss b = weight y
  minimum : ∀ (b : Nat) z y, (∀ i, 0 ≤ z i) →
    (∀ v, A z v + B y v = (b : Int)) → loss b ≤ weight y
  charge : Nat → Nat
  signed : ∀ b : Nat, ∃ z y,
    (∀ v, A z v + B y v = (b : Int)) ∧ charge b = weight y
  least : ∀ (b : Nat) z y, (∀ v, A z v + B y v = (b : Int)) → charge b ≤ weight y

variable (s : Charges I V Y)

theorem signed_shift (b : Nat) : s.charge b = s.charge (b%s.g) := by
  have d := Nat.mod_add_div b s.g
  obtain ⟨w,hw⟩ := (s.order (s.g*(b/s.g))).mpr (Nat.dvd_mul_right _ _)
  apply Nat.le_antisymm
  · obtain ⟨z,y,h,e⟩ := s.signed (b%s.g)
    rw [e]
    apply s.least b (fun i => z i + w i)
    intro v
    rw [s.add,hw]
    have q := h v
    omega
  · obtain ⟨z,y,h,e⟩ := s.signed b
    rw [e]
    apply s.least _ (fun i => z i + (-1) * w i)
    intro v
    rw [s.add,s.scale,hw]
    have q := h v
    omega

theorem signed_zero (b : Nat) : s.charge b = 0 ↔ s.g ∣ b := by
  constructor
  · intro a
    obtain ⟨z,y,h,e⟩ := s.signed b
    refine (s.order b).mp ⟨z, fun v => ?_⟩
    have u := h v
    rw [s.nofree y (e.symm.trans a) v, Int.add_zero] at u
    exact u
  · intro d
    obtain ⟨z,hz⟩ := (s.order b).mpr d
    apply Nat.eq_zero_of_le_zero
    rw [← s.cheap]
    exact s.least b z s.empty (by intro v; rw [hz,s.nofree s.empty s.cheap,Int.add_zero])

theorem charge_below (b : Nat) : s.charge (b%s.g) ≤ s.loss b := by
  obtain ⟨z,y,_,h,e⟩ := s.attained b
  rw [← signed_shift s b,e]
  exact s.least _ z y h

theorem finite_debt (z : I → Int) (L : List I) :
    ∃ t : Nat, ∀ i ∈ L, -(t : Int) ≤ z i := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+(z x).natAbs, ?_⟩
    intro i hmem
    rcases List.mem_cons.mp hmem with rfl | hi
    · omega
    · have l := h i hi
      omega

theorem pay_debt (z : I → Int) :
    ∃ t : Nat, ∀ i, 0 ≤ z i + (t : Int)*s.H i := by
  obtain ⟨k,h⟩ := finite_debt z s.names
  refine ⟨k, fun i => ?_⟩
  have y := h i (s.complete i)
  have x := Int.mul_le_mul_of_nonneg_left (s.pos i) (Int.natCast_nonneg k)
  omega

theorem fills (b : Nat) : ∃ t, s.loss (b+s.q*t) = s.charge (b%s.g) := by
  obtain ⟨z,y,h,e⟩ := s.signed b
  obtain ⟨t,ht⟩ := pay_debt s z
  have d := (s.order s.q).mp ⟨s.H,s.fill⟩
  refine ⟨t, Nat.le_antisymm ?_ ?_⟩
  · rw [← signed_shift s b,e]
    apply s.minimum _ _ _ ht
    intro v
    rw [s.add,s.scale,s.fill,Int.natCast_add, Int.natCast_mul, Int.mul_comm (t : Int)]
    have r := h v
    omega
  · have r := charge_below s (b+s.q*t)
    rw [mod_repeat d] at r
    exact r

theorem extend_free (b : Nat) : s.loss (b+s.q) ≤ s.loss b := by
  obtain ⟨z,y,p,h,e⟩ := s.attained b
  rw [e]
  refine s.minimum _ (fun i => z i + s.H i) _ ?_ ?_
  · intro i
    have u := p i
    have v := s.pos i
    omega
  · intro v
    rw [s.add,s.fill]
    have t := h v
    omega

def fromCharges (a : Charges I V Y) : Offsets where
  g := a.g
  q := a.q
  gp := a.gp
  qp := a.qp
  divides := (a.order a.q).mp ⟨a.H,a.fill⟩
  loss := a.loss
  charge := a.charge
  lower := charge_below a
  zero := by
    intro i hi
    rw [signed_zero]
    exact ⟨fun h => by have f := Nat.mod_eq_zero_of_dvd h; rw [Nat.mod_eq_of_lt hi] at f; exact f,
           fun h => by rw [h]; exact Nat.dvd_zero _⟩
  extend := extend_free a
  attain := fun r _ => fills a r

theorem least_period_of_charges (p : Nat) : TailPeriod s.loss p ↔ s.g ∣ p :=
  period_iff (fromCharges s) p

end Period
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Period.signed_shift
#print axioms Spectrum.History.Counter.Period.signed_zero
#print axioms Spectrum.History.Counter.Period.charge_below
#print axioms Spectrum.History.Counter.Period.finite_debt
#print axioms Spectrum.History.Counter.Period.pay_debt
#print axioms Spectrum.History.Counter.Period.fills
#print axioms Spectrum.History.Counter.Period.extend_free
#print axioms Spectrum.History.Counter.Period.least_period_of_charges
