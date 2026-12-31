import Guard
/- A deterministic binary conversation. The next speaker is fixed by the
   transcript. At a leaf the right party may still use its private input. -/
namespace Talk
set_option maxHeartbeats 1600000
variable {L R : Type}
inductive Tree (L R : Type) where
  | done : (R → Bool) → Tree L R
  | askL : (L → Bool) → Tree L R → Tree L R → Tree L R
  | askR : (R → Bool) → Tree L R → Tree L R → Tree L R

def value (x : L) (y : R) : Tree L R → Bool
  | .done k => k y
  | .askL f p q => if f x then value x y q else value x y p
  | .askR f p q => if f y then value x y q else value x y p
def size : Tree L R → Nat
  | .done _ => 1
  | .askL _ p q => size p + size q
  | .askR _ p q => size p + size q
def height : Tree L R → Nat
  | .done _ => 0
  | .askL _ p q => 1+max (height p) (height q)
  | .askR _ p q => 1+max (height p) (height q)
def exitNo (x : L) (y : R) : Tree L R → Nat
  | .done _ => 0
  | .askL f p q => if f x then size p + exitNo x y q else exitNo x y p
  | .askR f p q => if f y then size p + exitNo x y q else exitNo x y p

theorem place (p : Tree L R) (x : L) (y : R) : exitNo x y p < size p := by
  induction p <;> simp only [exitNo,size]
  · decide
  all_goals split <;> omega

theorem upper (p : Tree L R) : size p ≤ 2^height p := by
  have aux (a b m n : Nat) (h : a ≤ 2^m) (g : b ≤ 2^n) :
      a+b ≤ 2^(1+max m n) := by
    have v := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left m n)
    have w := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right m n)
    rw [Nat.add_comm 1,Nat.pow_succ]
    omega
  induction p with
  | done => simp [height,size]
  | askL f p q hp hq => exact aux _ _ _ _ hp hq
  | askR f p q hp hq => exact aux _ _ _ _ hp hq

/-- Mixing inputs from one transcript preserves Bob's answer for Bob's input. -/
theorem cross (p : Tree L R) (x z : L) (y w : R)
    (e : exitNo x y p = exitNo z w p) : value x w p = value z w p := by
  induction p with
  | done => rfl
  | askL f p q hp hq =>
    have a := place p x y
    have b := place p z w
    cases r : f x <;> cases t : f z <;> simp [exitNo,value,r,t] at e ⊢
    · exact hp e
    · omega
    · omega
    · exact hq e
  | askR f p q hp hq =>
    have a := place p x y
    have b := place p z w
    cases r : f y <;> cases t : f w <;> simp [exitNo,value,r,t] at e ⊢
    · exact hp e
    · omega
    · omega
    · exact hq e

theorem count {n m : Nat} (f : Fin n → Nat) (bound : ∀ i, f i < m)
    (inj : ∀ i j, f i=f j → i=j) : n ≤ m := by
  have h : ((List.finRange n).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    have a := List.nodup_finRange n
    exact List.Pairwise.imp (fun {i j} h e => h (inj i j e)) a
  have g : (List.finRange n).map f ⊆ List.range m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bound i)
  simpa using h.length_le_of_subset g

theorem lower {n : Nat} (p : Tree L R) (x : Fin n → L) (y : Fin n → R)
    (diag : ∀ i, value (x i) (y i) p = true)
    (sep : ∀ i j, value (x i) (y j) p = true → value (x j) (y i) p = true → i=j) :
    n ≤ 2 ^ height p := by
  apply Nat.le_trans _ (upper p)
  apply count (fun i => exitNo (x i) (y i) p) (fun i => place _ _ _)
  intro i j e
  exact sep i j ((cross p _ _ _ _ e).trans (diag j)) ((cross p _ _ _ _ e.symm).trans (diag i))

def send (k : Nat) (enc : L → Nat) (reply : Nat → R → Bool) : Tree L R :=
  match k with
  | 0 => .done (reply 0)
  | k+1 => .askL (fun x => decide (enc x%2=1))
      (send k (fun x => enc x/2) (fun a => reply (2*a)))
      (send k (fun x => enc x/2) (fun a => reply (2*a+1)))

theorem height_send (k : Nat) (enc : L → Nat) (reply : Nat → R → Bool) :
    height (send k enc reply) = k := by
  induction k generalizing enc reply with
  | zero => rfl
  | succ k ih => rw [send,height,ih,ih];omega

theorem eval_send (k : Nat) (enc : L → Nat) (reply : Nat → R → Bool) (x : L) (y : R)
    (h : enc x < 2^k) : value x y (send k enc reply) = reply (enc x) y := by
  induction k generalizing enc reply with
  | zero =>
    have t : enc x=0 := by rw [Nat.pow_zero] at h;omega
    rw [t]; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have t : enc x/2 < 2^k := by omega
    rw [send,value]
    split
    · rename_i a
      simp only [decide_eq_true_eq] at a
      rw [ih _ _ t]
      congr 1 <;> omega
    · rename_i a
      simp only [decide_eq_true_eq] at a
      rw [ih _ _ t]
      congr 1 <;> omega
end Talk
