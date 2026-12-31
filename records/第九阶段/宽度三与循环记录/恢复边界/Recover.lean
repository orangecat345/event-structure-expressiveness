import Std
/- Integer-scaled versions of the discrete comparison arguments.
   The analytic hypotheses are supplied separately in the paper. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

namespace Recover

theorem above (W P s : Nat → Int)
    (z : W 0 ≤ P 0)
    (incr : ∀ n, P n + s (n+1) ≤ P (n+1))
    (split : ∀ n, W (n+1) ≤ W n + s (n+1) ∨ W (n+1) ≤ P (n+1)) :
    ∀ n, W n ≤ P n := by
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    have a := incr n
    have b := split n
    omega

theorem below (W P s : Nat → Int) (D : Int)
    (z : P 0 + s 0 ≤ W 0 + 2*D)
    (o : P 1 + s 1 ≤ W 1 + 2*D)
    (slope : ∀ n, s n ≤ D) (pos : 0 ≤ D)
    (incr : ∀ n, P (n+1) ≤ P n + s n)
    (pick : ∀ n, min (W (n+1) + s (n+1+1)) (P (n+1+1)) ≤ W (n+1+1)) :
    ∀ n, P n + s n ≤ W n + 2*D := by
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    cases n with
    | zero => exact o
    | succ n =>
      have a := incr (n+1)
      have b := pick n
      have c := slope (n+1+1)
      omega

-- Pool two groups. The smaller positive normalised share is enough.
theorem leftRatio (u v k l : Nat) (le : u*l ≤ v*k) :
    u*(k+l) ≤ (u+v)*k := by
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_left le _

theorem pooled (u v k l : Nat) (hk : k > 0) (hl : l > 0) :
    (0 < k ∧ u*(k+l) ≤ (u+v)*k) ∨ (0 < l ∧ v*(k+l) ≤ (u+v)*l) := by
  cases Nat.le_total (u*l) (v*k) with
  | inl h => exact Or.inl ⟨hk, leftRatio u v k l h⟩
  | inr h =>
    right
    refine ⟨hl, ?_⟩
    rw [Nat.add_comm k l, Nat.add_comm u v]
    exact leftRatio v u l k h

-- A discrete criterion for superadditivity. The step chooses the block
-- with smaller ratio and bounds the other possibility by the whole goal.
theorem poolInduction (W : Nat → Nat → Int)
    (z : ∀ r, W r 0 = 0)
    (pick : ∀ r t k l, k+l > 0 →
       (∃ a : Int, W r k ≤ W r (k-1) + a ∧ k > 0 ∧
         min (W (r+t) (k-1+l) + a) (W r k + W t l) ≤ W (r+t) (k+l)) ∨
       (∃ a : Int, W t l ≤ W t (l-1) + a ∧ l > 0 ∧
         min (W (r+t) (k+(l-1)) + a) (W r k + W t l) ≤ W (r+t) (k+l))) :
    ∀ r t k l, W r k + W t l ≤ W (r+t) (k+l) := by
  intro r t
  have h : ∀ n k l : Nat, k+l = n → W r k + W t l ≤ W (r+t) (k+l) := by
    intro n
    induction n with
    | zero =>
      intro k l he
      have a : k = 0 := by omega
      have b : l = 0 := by omega
      simp [a,b,z]
    | succ n ih =>
      intro k l e
      rcases pick r t k l (by omega) with ⟨a,g,f,m⟩ | ⟨a,g,f,m⟩
      · have o := ih (k-1) l (by omega)
        omega
      · have o := ih k (l-1) (by omega)
        omega
  exact fun k l => h (k+l) k l rfl

theorem steps40 :
    2^52*2^40 < (5:Nat)^40 ∧ 5^40 < 2^53*2^40 ∧
    2^54*100000000^40 < 256309246^40 ∧ 256309246^40 < 2^55*100000000^40 ∧
    2^63 < 3^40 ∧ 3^40 < 2^64 := by decide +kernel

theorem steps109 :
    2^147*10000^109 < (25627:Nat)^109 ∧ 25627^109 < 2^148*10000^109 ∧
    2^148*100000000^109 < 256309246^109 ∧
    256309246^109 < 2^149*100000000^109 := by decide +kernel

#print axioms above
#print axioms below
#print axioms leftRatio
#print axioms pooled
#print axioms poolInduction
#print axioms steps40
#print axioms steps109
end Recover
