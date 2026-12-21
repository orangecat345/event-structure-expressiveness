import Std

namespace LocalFactor

-- The hypotheses below isolate the real power estimates. With f a scaled
-- copy of x^eta they are a concave transfer and a one-step increment bound.
variable (f : Nat → Nat) (L m : Nat)

theorem past_capacity
    (inc : ∀ a x : Nat, L ≤ a → x ≤ L →
        (m+1) * f (a+x) ≤ (m+1) * f a + m * f x)
    (xs : List Nat) (small : ∀ x ∈ xs, x ≤ L)
    (a : Nat) (ha : L ≤ a) :
    (m+1) * f (a+xs.sum) ≤ (m+1) * f a + m * (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun z hz => small z (by simp [hz])) (a+x) (by omega)
    have t := inc a x ha (small x (by simp))
    simp only [List.sum_cons, List.map_cons, ← Nat.add_assoc, Nat.mul_add]
    omega

theorem fill_capacity
    (sub : ∀ a x, f (a+x) ≤ f a + f x)
    (move : ∀ a x : Nat, a ≤ L → x ≤ L → L ≤ a+x →
        f L + f (a+x-L) ≤ f a + f x)
    (inc : ∀ a x : Nat, L ≤ a → x ≤ L →
        (m+1) * f (a+x) ≤ (m+1) * f a + m * f x)
    (xs : List Nat) (small : ∀ x ∈ xs, x ≤ L)
    (a : Nat) (ha : a ≤ L) (total : L ≤ a+xs.sum) :
    (m+1) * f (a+xs.sum) ≤ f L + m * (f a+(xs.map f).sum) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.sum_nil, Nat.add_zero] at total
    have eq : a = L := by omega
    simp [eq,Nat.add_mul,Nat.add_comm]
  | cons x xs ih =>
    have hx := small x (by simp)
    have ht : ∀ z ∈ xs, z ≤ L := fun z hz => small z (by simp [hz])
    rw [List.sum_cons, ← Nat.add_assoc] at total
    rw [List.sum_cons, ← Nat.add_assoc, List.map_cons, List.sum_cons]
    by_cases b : L ≤ a+x
    · have h := past_capacity f L m inc ((a+x-L)::xs)
        (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | k
          · omega
          · exact ht z k) L (by omega)
      simp only [List.sum_cons,List.map_cons,← Nat.add_assoc] at h
      rw [show L+(a+x-L)=a+x by omega] at h
      have k := Nat.mul_le_mul_left m (move a x ha hx b)
      rw [Nat.mul_add,Nat.mul_add] at k
      rw [Nat.add_mul m 1 (f L), Nat.one_mul, Nat.mul_add] at h
      rw [Nat.mul_add,Nat.mul_add]
      omega
    · have h := ih ht (a+x) (by omega) total
      apply Nat.le_trans h
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right (sub a x) _

theorem capacity
    (zero : f 0 = 0)
    (sub : ∀ a x, f (a+x) ≤ f a + f x)
    (move : ∀ a x : Nat, a ≤ L → x ≤ L → L ≤ a+x →
        f L + f (a+x-L) ≤ f a + f x)
    (inc : ∀ a x : Nat, L ≤ a → x ≤ L →
        (m+1) * f (a+x) ≤ (m+1) * f a + m * f x)
    (xs : List Nat) (small : ∀ x ∈ xs, x ≤ L)
    (total : L ≤ xs.sum) :
    (m+1) * f xs.sum ≤ f L + m * (xs.map f).sum := by
  simpa [zero] using fill_capacity f L m sub move inc xs small 0 (by omega) (by omega)

variable {I A : Type} [DecidableEq I]

theorem rectangle (R : (I → A) → Prop)
    (replace : ∀ r s, R r → R s → ∀ i, R (fun j => if j = i then s j else r j))
    (start : ∃ r, R r)
    (xs : List I) (all : ∀ i, i ∈ xs)
    (target : I → A) (each : ∀ i, ∃ r, R r ∧ r i = target i) :
    R target := by
  have patch : ∀ ys : List I, ∃ r, R r ∧ ∀ i ∈ ys, r i = target i := by
    intro ys
    induction ys with
    | nil =>
      obtain ⟨r,hr⟩ := start
      exact ⟨r,hr,by simp⟩
    | cons i ys ih =>
      obtain ⟨r,hr,ok⟩ := ih
      obtain ⟨s,hs,he⟩ := each i
      refine ⟨_, replace r s hr hs i, ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        simpa using he
      · simpa [h] using ok j ((List.mem_cons.mp hj).resolve_left h)
  obtain ⟨r,hr,ok⟩ := patch xs
  exact (show r = target from funext (fun i => ok i (all i))) ▸ hr

#print axioms capacity
#print axioms rectangle

end LocalFactor
