import Std

/-! The three tariffs, their ordering, a forced rectangle at equality and
the incidence-debt argument.  Named cut and incidence enumeration are
separate checks in branches.py and rigidity.py. No claim of an end-to-end
mechanized reduction of arbitrary circuits to the three branches. -/
namespace ExtraObservation

abbrev Count := Fin 4
def h (u : Count) := 2*u.val
def n (u : Count) := 50+h u
def base (x y z : Count) := n x*n y*n z
def pair (x y z : Count) (c : Nat := 16) := (52+h x)*(n y*n z+c)
def single (x y z : Count) :=
  base x y z + n y*n z + 3425 + 13*(h y+h z) + 39*h x
def uniform (x y z : Count) :=
  base x y z + 6079 + 39*(h x+h y+h z)
def price (x y z : Count) := min (pair x y z) (min (single x y z) (uniform x y z))

set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

theorem largest :
    ∀ x y z : Count, y < x →
      pair x y z < pair y x z ∧ pair x y z 78 < pair y x z 78 ∧
      single x y z < single y x z := by decide

def winsSingle (x y z : Count) : Prop :=
  (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 2)
def winsUniform (y z : Count) : Prop :=
  2 ≤ y ∨ (y = 1 ∧ z = 3)

instance (x y z : Count) : Decidable (winsSingle x y z) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))
instance (y z : Count) : Decidable (winsUniform y z) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

/-- x is the largest, y the smallest. These are counts of selected lamps. -/
theorem strictComparison :
    ∀ x y z : Count, y ≤ z → z ≤ x →
      (if winsSingle x y z then single x y z < min (pair x y z) (uniform x y z)
       else if winsUniform y z then uniform x y z < min (pair x y z) (single x y z)
       else pair x y z < min (single x y z) (uniform x y z)) := by decide

theorem tightGap : price 3 1 2 = 163792 ∧ single 3 1 2 = 163793 ∧ uniform 3 1 2 = 163795 := by decide

theorem boundary : price 0 0 0 + 240 = 2^17 ∧ uniform 0 0 0 = 2^17+7 ∧
    pair 0 0 0 78 = 2^17+2984 := by decide

theorem columnCost : 40*(13+13)+46*39+591 = 3425 ∧
    40*3*39+1399 = 6079 := by decide

/-- One exception costs at least 40 in the opposite ordinary axis.
We may abandon all its 10 incident gains and four remote parent gains. -/
theorem debt {M target k : Nat} (account : target + 40*k ≤ M + 10*k + 4*k) :
    target + 26*k ≤ M := by omega

theorem exactForcesNoDebt {M target k : Nat}
    (account : target + 40*k ≤ M + 10*k + 4*k) (fits : M ≤ target) :
    M = target ∧ k = 0 := by
  have bound := debt account
  omega

/-- Incidence prices can overlap when they respect each tag's capacity. -/
theorem weighted {n : Nat} (owed used capacity : Fin n → Nat)
    (within : ∀ i, used i ≤ capacity i) :
    (List.finRange n).foldl (fun a i => a + used i * owed i) 0 ≤
    (List.finRange n).foldl (fun a i => a + capacity i * owed i) 0 := by
  suffices ∀ (s : List (Fin n)) (a b : Nat), a ≤ b →
      s.foldl (fun t i => t + used i * owed i) a ≤
      s.foldl (fun t i => t + capacity i * owed i) b from this _ _ _ (Nat.le_refl _)
  intro s
  induction s with
  | nil => exact fun _ _ h => h
  | cons i _ ih =>
    intro a b h
    exact ih _ _ (Nat.add_le_add h (Nat.mul_le_mul_right _ (within i)))

/-- A distinct horizontal line cannot pay for either endpoint of H.
If its two endpoints each have a witness, the one already-paid code
must contain H times the entire pair. -/
theorem rectangle {X Q : Type} (H : X → Prop) (R : X → Bool → Q → Prop)
    (paid : Q)
    (has : ∀ i, ∃ q, ∀ x, H x → R x i q)
    (noOther : ∀ i q, (∀ x, H x → R x i q) → q = paid) :
    ∀ x, H x → ∀ i, R x i paid := by
  intro x hx i
  obtain ⟨q, hq⟩ := has i
  exact noOther i q hq ▸ hq x hx

/-- If every label has a fixed pair in the last two coordinates,
a persistent dual predecessor forces the same calibration at all endpoints. -/
theorem orientation {I T : Type} (row : T → Bool) (sign : I → Bool)
    (tag : T) (raw : Bool) (known : ∀ i, (raw ^^ sign i) = row tag) :
    ∀ i j, sign i = sign j := by
  intro i j
  have e := (known i).trans (known j).symm
  cases raw <;> simp_all

theorem lower {M : Nat} {x y z : Count}
    (branch : pair x y z ≤ M ∨ single x y z ≤ M ∨ uniform x y z ≤ M) :
    price x y z ≤ M := by
  unfold price
  omega

theorem sharp {M : Nat} {x y z : Count}
    (branch : pair x y z ≤ M ∨ single x y z ≤ M ∨ uniform x y z ≤ M)
    (a : M ≤ pair x y z) (b : M ≤ single x y z) (c : M ≤ uniform x y z) :
    M = price x y z := by
  have lb := lower branch
  unfold price at *
  omega

#print axioms largest
#print axioms strictComparison
#print axioms tightGap
#print axioms boundary
#print axioms columnCost
#print axioms exactForcesNoDebt
#print axioms weighted
#print axioms rectangle
#print axioms orientation
#print axioms sharp
end ExtraObservation
