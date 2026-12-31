import Std

/- Point-pair conservation for [4]^5. An erased coordinate can make two
   cards coincide. We therefore keep occurrences for each projection.
   This file does not assume that either the table or a projection is optimal. -/
namespace SliceCost
set_option maxHeartbeats 1500000

abbrev Letter := Fin 4
abbrev Axis := Fin 5
abbrev Word := Axis → Letter
abbrev Pair := Letter × Letter
abbrev Test := Axis × Pair

def choices : List Pair := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def axes : List Axis := [0,1,2,3,4]
def tests : List Test := axes.flatMap fun i => choices.map (fun r => (i,r))
def inside (x : Letter) (p : Pair) : Bool := x == p.1 || x == p.2
def step (x y : Letter) : Nat := if x=y then 0 else 1
def dist (x y : Word) : Nat :=
  step (x 0) (y 0) + step (x 1) (y 1) + step (x 2) (y 2) +
  step (x 3) (y 3) + step (x 4) (y 4)

def w : Nat → Int
  | 0 => 132
  | 1 => -6
  | 2 => 8
  | 3 => 6
  | _ => 12

def incident (x y : Letter) (p : Pair) : Bool := inside x p && inside y p
def val (n : Nat) (x y : Letter) (p : Pair) : Int :=
  if incident x y p then w (n-step x y) else 0

def entry (xy : Word × Word) (t : Test) : Int :=
  val (dist xy.1 xy.2) (xy.1 t.1) (xy.2 t.1) t.2

theorem pairs_count (x y : Letter) :
    (choices.filter (incident x y)).length = (if x=y then 3 else 1) := by
  revert x y
  decide

theorem axis_cost (n : Nat) (x y : Letter) :
    (choices.map (val n x y)).sum =
      (if x=y then 3*w n else w (n-1)) := by
  have count (l : List Pair) : (l.map (val n x y)).sum =
      Int.ofNat (l.filter (incident x y)).length * w (n-step x y) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      cases h : incident x y p with
      | false =>
        rw [List.map_cons, List.sum_cons, ih]
        simp [val, h]
      | true =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.filter_cons, h, ↓reduceIte, List.length_cons]
        simp [val,h,Int.add_comm,Int.add_mul]
  rw [count, pairs_count]
  by_cases h : x=y <;> simp [h,step]

theorem positive (x y : Word) (h : x ≠ y) : 0 < dist x y := by
  apply Nat.pos_of_ne_zero
  intro z
  have e : ∀ a b : Letter, step a b = 0 → a=b := by
    intro a b
    unfold step
    split <;> simp_all
  apply h
  funext i
  have idx : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
  unfold dist at z
  rcases idx with rfl|rfl|rfl|rfl|rfl <;> apply e <;> omega

def fee (d r : Nat) : Int := if r=0 then 3*w d else w (d-1)
theorem conservation (x y : Word) (h : x ≠ y) :
    (tests.map (entry (x,y))).sum = 60 := by
  have one (i : Axis) :
      ((choices.map (fun r => (i,r))).map (entry (x,y))).sum =
        fee (dist x y) (step (x i) (y i)) := by
    rw [List.map_map]
    change (choices.map (val (dist x y) (x i) (y i))).sum = _
    rw [axis_cost]
    by_cases a : x i=y i <;> simp [a,fee,step]
  have tiny (a b : Letter) : step a b = 0 ∨ step a b = 1 := by
    unfold step
    split <;> simp
  have pos := positive x y h
  simp only [tests, axes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
             List.map_append, List.sum_append, one]
  unfold dist at *
  rcases tiny (x 0) (y 0) with r0|r0 <;>
   rcases tiny (x 1) (y 1) with r1|r1 <;>
    rcases tiny (x 2) (y 2) with r2|r2 <;>
     rcases tiny (x 3) (y 3) with r3|r3 <;>
      rcases tiny (x 4) (y 4) with r4|r4 <;>
       simp [r0,r1,r2,r3,r4,fee,w] at pos ⊢

def cost (rows : List (Word × Word)) (t : Test) : Int :=
  (rows.map fun p => entry p t).sum

theorem add_list (l : List Test) (f g : Test → Int) :
    (l.map fun i => (f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem total (rows : List (Word × Word)) (h : ∀ p ∈ rows, p.1 ≠ p.2) :
    (tests.map (cost rows)).sum = 60 * Int.ofNat rows.length := by
  induction rows with
  | nil => simp [cost,tests,axes,choices]
  | cons a rows ih =>
    have e : cost (a::rows) = (fun t => entry a t + cost rows t) := by
      funext t
      simp [cost]
    rcases a with ⟨x,y⟩
    rw [e,add_list,conservation x y (h (x,y) (by simp)),ih (by
      intro r hr
      exact h r (by simp [hr]))]
    have addOne (n : Nat) : Int.ofNat (n+1) = Int.ofNat n + 1 := by simp
    rw [List.length_cons,addOne]
    omega

theorem size_76 (rows : List (Word × Word)) (h : ∀ p ∈ rows, p.1 ≠ p.2)
    (n : rows.length = 2850) : (tests.map (cost rows)).sum = 171000 := by
  rw [total rows h,n]
  decide

theorem balanced (a b c d : Nat) (h : a≤b ∧ b≤c ∧ c≤d)
    (cover : 35≤a+b) (tot : a+b+c+d=76) (noTwo : 38≤a+c) :
    (a=18 ∧ b=18 ∧ c=20 ∧ d=20) ∨ (a=19 ∧ b=19 ∧ c=19 ∧ d=19) := by
  omega

end SliceCost

namespace SliceCost

theorem substitution (d₂ d₃ d₄ u : Nat) (h : 7 ≤ d₂+d₃+d₄+u)
    (o : d₄≤d₃ ∧ d₃≤d₂) :
    85 ≤ 15*d₂ + 10*(d₃+d₄) + 15*u := by omega

theorem corner (x r s t : Nat) (a : 25≤r ∧ 25≤s ∧ 25≤t)
    (b : 35≤x+r ∧ 35≤x+s ∧ 35≤x+t) :
    85 ≤ x+r+s+t ∧ (x+r+s+t = 85 → x=10 ∧ r=25 ∧ s=25 ∧ t=25) := by
  omega

theorem total_types :
    10*16*768*12*2*9^3=2149908480 ∧
    9+162+27+27+54+54+324+54+18=9^3 := by decide

#print axioms pairs_count
#print axioms axis_cost
#print axioms positive
#print axioms conservation
#print axioms add_list
#print axioms total
#print axioms size_76
#print axioms balanced
#print axioms substitution
#print axioms corner
#print axioms total_types
end SliceCost
