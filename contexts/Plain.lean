import Std
namespace Plain

/-- Count all labels on the two sides. Each label has an equal number
of single-side codes for the two markers, whence the division by 2. -/
theorem divisor (m q a b : Nat) (cover : m*(a+b)=q*(m+1)) : m ∣ q := by
  have first : m ∣ q*(m+1) := by rw [←cover]; exact Nat.dvd_mul_right _ _
  have both := Nat.dvd_sub first (Nat.dvd_mul_left m q)
  simpa [Nat.mul_add] using both

/-- There must be a large block on either side. If both minimal
remainders are positive then at most two of the blocks can be passive.
When both passive blocks occur, a large active block needs two full labels. -/
theorem blocks (m w passive full : Nat)
    (even : ∃ k, m=2*k) (few : passive ≤ 2)
    (pay : m ≤ full + passive) (limit : full ≤ 2*w)
    (large : passive=2 → m+1 ≤ full + passive) : m ≤ 2*w := by
  obtain ⟨k,he⟩ := even
  by_cases e : passive=2
  · specialize large e
    omega
  · omega

theorem threshold (m j w z r s : Nat) (small : j<m)
    (eq : m*(w+z)+(r+s)=m*j+j)
    (ra : r<j) (sa : s<j)
    (costA : 0<r → m ≤ 2*w) (costB : 0<s → m ≤ 2*z) : False := by
  have sum : w+z=j := by
    by_cases a : w+z < j
    · have h := Nat.mul_le_mul_left m (show w+z+1 ≤ j by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    by_cases b : j < w+z
    · have h := Nat.mul_le_mul_left m (show j+1 ≤ w+z by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    omega
  rw [sum] at eq
  specialize costA (by omega)
  specialize costB (by omega)
  omega

theorem lower (m q a b : Nat) (pos : 0<m) (cover : m*(a+b)=q*(m+1))
    (partition : ∀ j, q=m*j → j<m →
      ∃ w z r s, a=m*w+r ∧ b=m*z+s ∧ r<j ∧ s<j ∧
        (0<r → m ≤ 2*w) ∧ (0<s → m ≤ 2*z)) : m*m ≤ q := by
  obtain ⟨j,hj⟩ := divisor m q a b cover
  by_cases small : j<m
  · obtain ⟨w,z,r,s,ea,eb,ra,sb,x,y⟩ := partition j hj small
    rw [hj,Nat.mul_assoc] at cover
    have eq := Nat.mul_left_cancel pos cover
    rw [ea,eb,Nat.mul_add j m,Nat.mul_one,Nat.mul_comm j m] at eq
    exfalso
    apply threshold m j w z r s small _ ra sb x y
    rw [Nat.mul_add]
    omega
  · rw [hj]
    exact Nat.mul_le_mul_left m (by omega)

/-- The vector coordinates are abstract. 0 denotes the empty signal word,
1 is a distinguished nonempty vector. The opposite active slot lookup
is a bijection between the crossed slots and the nonpassive positions. -/
structure Word where
  side : Bool
  signal : Nat
  pad : Nat
  slot : Nat
  flag : Bool
deriving DecidableEq, Repr

def passive (b x i : Nat) : Prop := x=1 ∨ (x=0 ∧ i<b)
instance (b x i : Nat) : Decidable (passive b x i) := by unfold passive; infer_instance

def gate (bound : Bool → Nat) (rev : Bool → Nat → Nat → Nat × Nat)
    (side : Bool) (u : Word) : Word :=
  if u.side ≠ side then u
  else if passive (bound side) u.signal u.slot then
    ⟨side,0,u.pad,u.slot,u.flag⟩
  else
    let p := rev (!side) u.signal u.slot
    ⟨!side,u.pad,p.1,p.2,!u.flag⟩

variable (bound : Bool → Nat) (rev : Bool → Nat → Nat → Nat × Nat)

theorem direct (a : Bool) (z i : Nat) (c : Bool) :
    gate bound rev a ⟨a,1,z,i,c⟩ = ⟨a,0,z,i,c⟩ ∧
    gate bound rev (!a) ⟨a,1,z,i,c⟩ = ⟨a,1,z,i,c⟩ := by
  simp [gate,passive]

theorem cross (a : Bool) (x y i j z : Nat) (c : Bool)
    (miss : ¬passive (bound (!a)) y j) (back : rev a y j = (z,i)) :
    gate bound rev a ⟨!a,y,x,j,c⟩ = ⟨!a,y,x,j,c⟩ ∧
    gate bound rev (!a) ⟨!a,y,x,j,c⟩ = ⟨a,x,z,i,!c⟩ := by
  simp [gate,miss,back]

theorem paired (a : Bool) (z i : Nat) (c : Bool) (active : i < bound a) :
    gate bound rev a ⟨a,0,z,i,!c⟩ = ⟨a,0,z,i,!c⟩ := by
  simp [gate,passive,active]

def squash (b i : Nat) (t : Bool) : Nat :=
  if i<b then 2*i+t.toNat else b+i

theorem unsquash (b i j : Nat) (w v c : Bool)
    (hw : i ≥ b → w=false) (hv : j ≥ b → v=false)
    (eq : squash b i (xor w c) = squash b j (xor v c)) : i=j ∧ w=v := by
  cases c <;> cases w <;> cases v <;> simp [squash] at * <;>
    (repeat' split at eq) <;> omega

#print axioms divisor
#print axioms blocks
#print axioms threshold
#print axioms lower
#print axioms direct
#print axioms cross
#print axioms paired
#print axioms unsquash
end Plain
