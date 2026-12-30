import Std
namespace Spectrum.History.Counter
namespace Period

def total (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total x n + x n

def Adj (k i j : Nat) := i < k ∧ j < k ∧ (j = i ∨ j = i+1)

def PairOK (k b : Nat) (x y : Nat → Nat) (i j : Nat) :=
  b+x i ≤ total x k+y j ∧ b+y j ≤ total y k+x i

def Covers (k b : Nat) (x y : Nat → Nat) :=
  b ≤ total x k ∧ b ≤ total y k ∧ ∀ i j, Adj k i j → PairOK k b x y i j

def levels (q r i : Nat) := q + if i < r then 1 else 0
def fee (k b : Nat) := if b % k = 0 then 0 else 1

theorem total_constant (x : Nat → Nat) (v n : Nat)
    (h : ∀ i, i < n → x i = v) : total x n = n*v := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih (fun i a => h i (by omega)), h n (by omega), Nat.succ_mul]

theorem total_levels (q r n : Nat) : total (levels q r) n = n*q + min n r := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Nat.succ_mul]
    unfold levels
    split <;> omega

theorem exchange_forces (x y : Nat → Nat) {b k : Nat}
    (h : Covers k b x y) (e : total x k + total y k = 2*b) :
    k ∣ b := by
  obtain ⟨a,c,t⟩ := h
  have pair : ∀ i j, Adj k i j → x i = y j := by
    intro i j f
    have u := t i j f
    unfold PairOK at u
    omega
  have con : ∀ i, i < k → x i = x 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have p := pair i (i+1) (by unfold Adj; omega)
      have z := pair (i+1) (i+1) (by unfold Adj; omega)
      exact z.trans (p.symm.trans (ih (by omega)))
  have f := total_constant x (x 0) k con
  exact ⟨x 0, by omega⟩

theorem chain_lower (x y : Nat → Nat) {b k : Nat} (h : Covers k b x y) :
    2*b + fee k b ≤ total x k + total y k := by
  have m := h.1
  have n := h.2.1
  unfold fee
  split
  · omega
  · next f =>
    have ne : total x k + total y k ≠ 2*b :=
      fun e => f (Nat.mod_eq_zero_of_dvd (exchange_forces x y h e))
    omega

theorem prefix_schedule (k b : Nat) (hk : 0 < k) :
    ∃ x y, Covers k b x y ∧ total x k + total y k = 2*b + fee k b := by
  let q := b/k
  let r := b%k
  let c := fee k b
  have z : r+k*q=b := Nat.mod_add_div b k
  have hr : r < k := Nat.mod_lt _ hk
  have hc : c = if r=0 then 0 else 1 := rfl
  have he : r+c ≤ k := by split at hc <;> omega
  have tx : total (levels q r) k = b := by rw [total_levels]; omega
  have ty : total (levels q (r+c)) k = b+c := by rw [total_levels]; omega
  refine ⟨levels q r, levels q (r+c), ⟨by omega, by omega, ?_⟩, by change _ = 2*b+c; omega⟩
  intro i j a
  unfold PairOK
  rw [tx,ty]
  unfold Adj at a
  unfold levels
  split at hc <;> split <;> split <;> omega

theorem exact_chain (k b : Nat) (hk : 0 < k) :
    (∃ x y, Covers k b x y ∧ total x k + total y k = 2*b + fee k b) ∧
    (∀ x y, Covers k b x y → 2*b + fee k b ≤ total x k + total y k) :=
  ⟨prefix_schedule k b hk, fun x y h => chain_lower x y h⟩

/-- At exactly 2*b layers, the two equal prefixes can miss only one row.
Its complementary row is still covered. -/
theorem single_deficit (k b : Nat) (hk : 0 < k) :
    ∃ x, total x k = b ∧
      ∀ i j, Adj k i j →
        (b + x j ≤ total x k + x i) ∧
        (b + x i > total x k + x j ↔ (i+1 = b%k ∧ j = b%k)) := by
  let r := b%k
  have hr : b%k < k := Nat.mod_lt _ hk
  have z := Nat.mod_add_div b k
  have h : total (levels (b/k) r) k = b := by
    rw [total_levels]
    unfold r
    omega
  refine ⟨levels (b/k) r, h, ?_⟩
  intro i j a
  rw [h]
  unfold Adj at a
  unfold levels r
  split <;> split <;> omega

theorem one_more_bit_at_128 : 64*2+fee 2 2 = 128 ∧ 64*2+fee 3 2 = 129 ∧
    64*3+fee 2 3 = 193 ∧ 64*3+fee 3 3 = 192 := by decide

end Period
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Period.total_constant
#print axioms Spectrum.History.Counter.Period.total_levels
#print axioms Spectrum.History.Counter.Period.exchange_forces
#print axioms Spectrum.History.Counter.Period.chain_lower
#print axioms Spectrum.History.Counter.Period.prefix_schedule
#print axioms Spectrum.History.Counter.Period.exact_chain
#print axioms Spectrum.History.Counter.Period.single_deficit
#print axioms Spectrum.History.Counter.Period.one_more_bit_at_128
