import Std

namespace Construction

-- The symbols denote the branch values before and after toggling a bit.
-- A bank of 2^k bit positions uses a k-bit address.
theorem address {k : Nat} (syndrome target : BitVec k) :
    syndrome ^^^ (syndrome ^^^ target) = target := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

-- The second toggle chooses a checksum in the other bank.
theorem selectLeft (i : Nat) : i % 2 = (i % 2) % 2 := by omega
theorem selectRight (i : Nat) : (1 - i % 2) % 2 ≠ i % 2 := by omega

-- Minimum remaining length at a shared code works for every incoming budget.
theorem suffix (incoming cap best offered : Nat) (h : best ≤ offered)
    (fit : incoming + offered ≤ cap) : incoming + best ≤ cap := by omega

-- A three-edge return to the very same code has an even length.
theorem triple (x y z : Bool) :
    (x != y).toNat + (y != z).toNat + (z != x).toNat =
      2 * (if x = y ∧ y = z then 0 else 1) := by
  cases x <;> cases y <;> cases z <;> decide

-- Blind guards and updates. The language has maximal words abc, acb, bca.
-- At the root c is forbidden. At a and b, c is enabled.
-- At b, a is forbidden. At bc, a is enabled. At ab, c is enabled.
private theorem other (r x : Bool) (hx : x ≠ r) : x = (!r) := by
  cases r <;> cases x <;> simp_all

theorem forced (root : Bool) (a b c : Bool → Bool) (ga gc : Bool → Bool)
    (h0 : gc root = false)
    (ha : gc (a root) = true)
    (hb : gc (b root) = true)
    (hab : gc (b (a root)) = true)
    (hba : ga (b root) = false)
    (hbca : ga (c (b root)) = true) :
    c (b (a root)) ≠ b (c (a root)) := by
  have ne (x : Bool) (h : gc x = true) : x = !root := by
    have hx : x ≠ root := by intro he; rw [he,h0] at h; contradiction
    exact other root x hx
  have h1 := ne _ hb
  have h2 : c (!root) ≠ !root := by
    rw [h1] at hba hbca
    intro eq
    rw [eq,hba] at hbca
    contradiction
  have h3 : c (!root) = root := by simpa using other _ _ h2
  rw [ne _ hab,ne _ ha,h3,h1]
  simp

-- A finite word checker independent of the Python minimizer.
def words : List (List Nat) :=
  [[],[0],[1],[0,1],[0,2],[1,2],[0,1,2],[0,2,1],[1,2,0]]

def code (merge : Bool) (w : List Nat) : Nat :=
  w.foldl (fun q e => if merge && (q == 2 || e == 2) then 2
                       else if e == 2 then 0 else 1) 0

def valid (merge : Bool) : Bool :=
  words.all fun w =>
    let q := code merge w
    [0,1,2].all fun e =>
      let enabled := if e == 0 then q != 1 else if e == 1 then true else q == 1
      w.contains e || (enabled == words.contains (w ++ [e]))

theorem attainable : valid false = true ∧ valid true = true ∧
    code true [0,1,2] = code true [0,2,1] ∧ code false [0,1,2] ≠ code false [0,2,1] := by
  decide

-- Equal residues in a block of at most B consecutive positions force equality.
theorem block (j k B : Nat) (ord : j ≤ k) (gap : k < j + B)
    (same : j % B = k % B) : j = k := by
  have e : j + B * (k / B) = k + B * (j / B) := by
    have hj := Nat.mod_add_div j B
    have hk := Nat.mod_add_div k B
    omega
  by_cases h : j / B < k / B
  · have d := Nat.mul_le_mul_left B h
    rw [Nat.mul_succ] at d
    omega
  · have d := Nat.mul_le_mul_left B (Nat.le_of_not_gt h)
    omega

-- Squared supporting-price inequalities for the (4,3) chain pair.
def price (b : Fin 6) : Nat :=
  ([12,6,4,2,2,1].getD b.val 0)^2 * 3^b.val

theorem support : ∀ b : Fin 6, 108 ≤ price b ∧
    (b.val % 2 = 0 → 144 ≤ price b) ∧
    (price b = 108 ↔ b.val = 1 ∨ b.val = 3) := by decide

-- For each background at least one of a, ab and ac misses both anchors.
theorem outside {S : Type} (E B : S → Prop) (β γ : S → S) (x : S)
    (hx : ¬ E x) (hz : ¬ E (β x))
    (eb : ∀ u, E u → B (β u)) (bq : ∀ u, B u → ¬ B (γ u))
    (square : γ (β x) = β (γ x)) :
    (¬ E x ∧ ¬ B x) ∨ (¬ E (β x) ∧ ¬ B (β x)) ∨ (¬ E (γ x) ∧ ¬ B (γ x)) := by
  by_cases h : B x
  · by_cases g : B (β x)
    · right; right
      refine ⟨fun e => ?_, bq _ h⟩
      exact bq _ g (square.symm ▸ eb _ e)
    · exact Or.inr (Or.inl ⟨hz,g⟩)
  · exact Or.inl ⟨hx,h⟩

#print axioms support
#print axioms outside
#print axioms block
#print axioms address
#print axioms selectLeft
#print axioms selectRight
#print axioms suffix
#print axioms triple
#print axioms forced
#print axioms attainable
end Construction
