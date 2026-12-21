import Std

namespace Resource

-- Integer-valued instance of the contextual preorder. The polynomial
-- semiring and the asymptotic argument are specified in the paper.
structure Cost (S : Type) where
  add : S → S → S
  mul : S → S → S
  unit : S
  num : Nat → S
  cost : S → Nat
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one : ∀ a, mul a unit = a
  dist : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  bank : ∀ a b, cost (add a b) = cost a + cost b
  scalar : ∀ n b, cost (mul (num n) b) = n * cost b
  norm : cost unit = 1
  submul : ∀ a b, cost (mul a b) ≤ cost a * cost b

variable {S : Type} (M : Cost S)
def Le (a b : S) := ∀ c, M.cost (M.mul a c) ≤ M.cost (M.mul b c)

theorem compatible {a b x y : S} (h : Le M a b) (g : Le M x y) :
    Le M (M.add a x) (M.add b y) ∧ Le M (M.mul a x) (M.mul b y) := by
  constructor
  · intro c
    rw [M.dist, M.dist, M.bank, M.bank]
    exact Nat.add_le_add (h c) (g c)
  · intro c
    rw [M.assoc]
    apply Nat.le_trans (h (M.mul x c))
    rw [← M.assoc, M.comm b x, M.comm b y, M.assoc, M.assoc]
    exact g (M.mul b c)

theorem rank (a : S) (n : Nat) : Le M a (M.num n) ↔ M.cost a ≤ n := by
  constructor
  · intro h
    have t := h M.unit
    rw [M.one a, M.scalar, M.norm,Nat.mul_one] at t
    exact t
  · intro h c
    rw [M.scalar]
    exact Nat.le_trans (M.submul a c) (Nat.mul_le_mul_right _ h)

theorem compare (a : S) (p q : Nat) :
    Le M (M.num p) (M.mul (M.num q) a) ↔
      ∀ c, p * M.cost c ≤ q * M.cost (M.mul a c) := by
  unfold Le
  simp only [M.scalar,M.assoc]

theorem freeze (a : S) (k : Nat) (upper : M.cost a ≤ k)
    (slices : ∀ c, k * M.cost c ≤ M.cost (M.mul a c)) :
    ∀ c, M.cost (M.mul a c) = k * M.cost c := by
  intro c
  exact Nat.le_antisymm
    (Nat.le_trans (M.submul a c) (Nat.mul_le_mul_right _ upper)) (slices c)

section Dual
variable {I J : Type}

def total (l : List I) (f : I → Int) := (l.map f).sum

theorem mono (l : List I) (f g : I → Int) (le : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    exact Int.add_le_add (le a (by simp)) (ih (fun i hi => le i (by simp [hi])))

theorem sum_add (l : List I) (f g : I → Int) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem scale (l : List I) (f : I → Int) (k : Int) :
    total l (fun i => k * f i) = k * total l f := by
  induction l with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at *
    rw [ih]

theorem swap (l : List I) (r : List J) (m : I → J → Int) :
    total l (fun i => total r (m i)) = total r (fun j => total l (fun i => m i j)) := by
  induction l with
  | nil =>
    have z : total r (fun _ => 0) = 0 := by
      simpa using scale r (fun _ => 0) 0
    simpa [total] using z.symm
  | cons a t ih =>
    change total r (m a) + total t (fun i => total r (m i)) =
      total r (fun j => m a j + total t (fun i => m i j))
    rw [ih,sum_add]

-- After clearing denominators, the LP entries, weights and bounds are integral.
theorem dual (l : List I) (r : List J) (a : I → J → Int)
    (x c : J → Int) (y b : I → Int)
    (px : ∀ j ∈ r, 0 ≤ x j) (py : ∀ i ∈ l, 0 ≤ y i)
    (primal : ∀ i ∈ l, b i ≤ total r (fun j => a i j * x j))
    (prices : ∀ j ∈ r, total l (fun i => y i * a i j) ≤ c j) :
    total l (fun i => y i * b i) ≤ total r (fun j => x j * c j) := by
  calc
    _ ≤ total l (fun i => y i * total r (fun j => a i j * x j)) :=
      mono _ _ _ fun i hi => Int.mul_le_mul_of_nonneg_left (primal i hi) (py i hi)
    _ = total l (fun i => total r (fun j => x j * (y i * a i j))) := by
      simp only [← scale,Int.mul_comm,Int.mul_left_comm]
    _ = total r (fun j => total l (fun i => x j * (y i * a i j))) :=
      swap l r (fun i j => x j * (y i * a i j))
    _ ≤ _ := by
      apply mono
      intro j hj
      rw [scale]
      exact Int.mul_le_mul_of_nonneg_left (prices j hj) (px j hj)
end Dual

#print axioms compatible
#print axioms rank
#print axioms compare
#print axioms freeze
#print axioms dual
end Resource
