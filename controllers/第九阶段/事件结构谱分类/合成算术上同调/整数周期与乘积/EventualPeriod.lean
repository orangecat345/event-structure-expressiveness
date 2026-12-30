import Std
namespace Spectrum.History.Counter
namespace Period

/-- Multiplying the loss by a common denominator puts it in Nat.
A signed optimum may initially use negative entries on free columns.
The witnesses in 'attain' are after these entries have been cleared. -/
structure Offsets where
  g : Nat
  q : Nat
  gp : 0 < g
  qp : 0 < q
  divides : g ∣ q
  loss : Nat → Nat
  charge : Nat → Nat
  lower : ∀ b, charge (b % g) ≤ loss b
  zero : ∀ i, i < g → (charge i = 0 ↔ i = 0)
  extend : ∀ b, loss (b+q) ≤ loss b
  attain : ∀ r, r < q → ∃ j, loss (r + q*j) = charge (r % g)

def TailPeriod (f : Nat → Nat) (p : Nat) :=
  ∃ t, ∀ n, t ≤ n → f (n+p) = f n

theorem mod_shift {g p : Nat} (hp : g ∣ p) (n : Nat) :
    (n+p) % g = n % g := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp, Nat.add_zero, Nat.mod_mod]

theorem mod_repeat {g p : Nat} (hp : g ∣ p) (n j : Nat) :
    (n+p*j) % g = n % g :=
  mod_shift (Nat.dvd_trans hp (Nat.dvd_mul_right p j)) n

theorem padded (s : Offsets) {r j : Nat}
    (h : s.loss (r + s.q*j) = s.charge (r % s.g))
    (i : Nat) (hi : j ≤ i) :
    s.loss (r + s.q*i) = s.charge (r % s.g) := by
  induction hi with
  | refl => exact h
  | @step i _ ih =>
    have e := s.extend (r+s.q*i)
    rw [ih] at e
    have l := s.lower (r+s.q*(i+1))
    rw [mod_repeat s.divides] at l
    rw [Nat.mul_succ, ← Nat.add_assoc] at l ⊢
    exact Nat.le_antisymm e l

theorem common_stage (s : Offsets) (u : Nat) (hu : u ≤ s.q) :
    ∃ t, ∀ r, r < u → ∀ j, t ≤ j →
      s.loss (r+s.q*j) = s.charge (r%s.g) := by
  induction u with
  | zero => exact ⟨0, by intros; omega⟩
  | succ u ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    obtain ⟨j, hj⟩ := s.attain u (by omega)
    refine ⟨max t j, ?_⟩
    intro r h i hi
    by_cases he : r = u
    · subst r
      exact padded s hj i (by omega)
    · exact ht r (by omega) i (by omega)

theorem exact_tail (s : Offsets) :
    ∃ t, ∀ b, t ≤ b → s.loss b = s.charge (b%s.g) := by
  obtain ⟨t, ht⟩ := common_stage s s.q (Nat.le_refl _)
  refine ⟨s.q*t, ?_⟩
  intro b hb
  have h : t ≤ b/s.q := (Nat.le_div_iff_mul_le s.qp).mpr (by rwa [Nat.mul_comm])
  have p := ht (b%s.q) (Nat.mod_lt _ s.qp) (b/s.q) h
  have m := mod_repeat s.divides (b%s.q) (b/s.q)
  rw [Nat.mod_add_div] at p m
  exact p.trans (congrArg s.charge m.symm)

theorem zeros (s : Offsets) :
    ∃ t, ∀ b, t ≤ b → (s.loss b = 0 ↔ s.g ∣ b) := by
  obtain ⟨t,ht⟩ := exact_tail s
  refine ⟨t, fun b hb => ?_⟩
  rw [ht b hb, s.zero _ (Nat.mod_lt _ s.gp)]
  exact ⟨Nat.dvd_of_mod_eq_zero,Nat.mod_eq_zero_of_dvd⟩

theorem period_iff (s : Offsets) (p : Nat) :
    TailPeriod s.loss p ↔ s.g ∣ p := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨u,hu⟩ := zeros s
    let n := s.g*(t+u)
    have hn : t+u ≤ n := Nat.le_mul_of_pos_left _ s.gp
    have d : s.g ∣ n := Nat.dvd_mul_right _ _
    have hz := (hu n (by omega)).mpr d
    exact (Nat.dvd_add_right d).mp ((hu (n+p) (by omega)).mp ((ht n (by omega)).trans hz))
  · intro hp
    obtain ⟨t,ht⟩ := exact_tail s
    exact ⟨t, fun n hn => by rw [ht _ (by omega : t ≤ n+p), ht n hn,mod_shift hp]⟩

theorem minimum_period (s : Offsets) :
    TailPeriod s.loss s.g ∧ ∀ p, 0 < p → TailPeriod s.loss p → s.g ≤ p :=
  ⟨(period_iff s _).mpr (Nat.dvd_refl _),
    fun p hp h => Nat.le_of_dvd hp ((period_iff s p).mp h)⟩

theorem period_mono (s t : Offsets) (h : ∀ b, s.loss b ≤ t.loss b) :
    s.g ∣ t.g := by
  obtain ⟨v,hv⟩ := zeros s
  obtain ⟨u,hu⟩ := zeros t
  let n := t.g*(u+v)
  have hn : u+v ≤ n := Nat.le_mul_of_pos_left _ t.gp
  have d : t.g ∣ n := Nat.dvd_mul_right _ _
  have x : s.g ∣ n := (hv n (by omega)).mp (Nat.eq_zero_of_le_zero
    (by have y := h n; rw [(hu n (by omega)).mpr d] at y; exact y))
  have y := (Nat.dvd_add_right d).mpr (Nat.dvd_refl _)
  have z := (hu (n+t.g) (by omega)).mpr y
  exact (Nat.dvd_add_right x).mp ((hv (n+t.g) (by omega)).mp
    (Nat.eq_zero_of_le_zero (by have y' := h (n+t.g); rw [z] at y'; exact y')))

end Period
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Period.mod_shift
#print axioms Spectrum.History.Counter.Period.mod_repeat
#print axioms Spectrum.History.Counter.Period.padded
#print axioms Spectrum.History.Counter.Period.common_stage
#print axioms Spectrum.History.Counter.Period.exact_tail
#print axioms Spectrum.History.Counter.Period.zeros
#print axioms Spectrum.History.Counter.Period.period_iff
#print axioms Spectrum.History.Counter.Period.minimum_period
#print axioms Spectrum.History.Counter.Period.period_mono
