import Std
namespace Stars
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

/-- Unnormalized sum over the Boolean cube of dimension n. -/
def mass : Nat → (List Bool → Nat) → Nat
| 0, f => f []
| n+1, f => mass n (fun r => f (false::r)) + mass n (fun r => f (true::r))

def inc (f : List Bool → Nat) : Prop :=
  ∀ l r : List Bool, f (l ++ false::r) ≤ f (l ++ true::r)

theorem restrict {f} (h : inc f) (b : Bool) : inc (fun r => f (b::r)) :=
  fun l r => h (b::l) r

theorem increase {f g} (a : inc f) (b : inc g) :
    inc (fun l => f l * g l) := fun l r => Nat.mul_le_mul (a l r) (b l r)

theorem monotonous (n : Nat) (f g) (a : ∀ r, f r ≤ g r) : mass n f ≤ mass n g := by
  induction n generalizing f g with
  | zero => exact a []
  | succ n ih =>
    rw [mass,mass]
    exact Nat.add_le_add (ih _ _ (fun r => a (false::r))) (ih _ _ (fun r => a (true::r)))

theorem corners (a b c d : Nat) (h : a≤b) (k : c≤d) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le k
  rw [hx,hy]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem associate (n : Nat) (f g) (hf : inc f) (hg : inc g) :
    mass n f * mass n g ≤ 2^n * mass n (fun r => f r * g r) := by
  induction n generalizing f g with
  | zero => simp [mass]
  | succ n ih =>
    have i := ih _ _ (restrict hf false) (restrict hg false)
    have j := ih _ _ (restrict hf true) (restrict hg true)
    have h : mass n (fun r => f (false::r)) ≤ mass n (fun r => f (true::r)) :=
      monotonous n _ _ (hf [])
    have k : mass n (fun r => g (false::r)) ≤ mass n (fun r => g (true::r)) :=
      monotonous n _ _ (hg [])
    have u := corners _ _ _ _ h k
    rw [mass,mass,mass,Nat.pow_succ, Nat.mul_right_comm (2^n) 2,
        Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_two]
    omega

/-- Two admissible missing sets with equal OR readings have the
    same representative positions. -/
def exposed {I J : Type} (H : J → I → Prop) (X : I → Prop) (j : J) :=
  ∀ i, H j i → X i
def good {I J : Type} (H : J → I → Prop) (T X : I → Prop) :=
  ∀ i, T i → X i → ∃ j, H j i ∧ exposed H X j
theorem readBack {I J : Type} (H : J → I → Prop) (T X Y : I → Prop)
    (hx : good H T X) (hy : good H T Y) (e : ∀ j, exposed H X j ↔ exposed H Y j)
    (i : I) (a : T i) : X i ↔ Y i := by
  constructor
  · intro b; obtain ⟨j,r,t⟩ := hx i a b
    exact (e j).mp t i r
  · intro b; obtain ⟨j,r,t⟩ := hy i a b
    exact (e j).mpr t i r

theorem injective {I J : Type} (H : J → I → Prop) (T X Y : I → Prop)
    (meet : ∀ j, ∃ i, H j i ∧ T i)
    (different : X ≠ Y → ∃ j, ∀ i, H j i → ¬ (X i ↔ Y i))
    (hx : good H T X) (hy : good H T Y) (e : ∀ j, exposed H X j ↔ exposed H Y j) :
    X = Y := by
  apply Classical.byContradiction; intro k
  obtain ⟨j,u⟩ := different k
  obtain ⟨i,h,a⟩ := meet j
  exact u i h (readBack H T X Y hx hy e i a)

/- Half positions and rational factors written as numerator/denominator. -/
structure Price where
  units : Nat
  num : Nat
  den : Nat

def target : Nat → Nat
| 0 => 1
| 1 => 2
| 2 => 3
| 3 => 5
| 4 => 9
| n+5 => 5*target (n+2)

def fee (c : Nat) (s : List Nat) : Price :=
  if c=0 then ⟨1,1,1⟩ else
  if s=[] then ⟨2*c,2^(c-1)+1,2^c⟩ else
  let p := (s.map (fun b => 2^(b-1))).prod
  let q := (s.map (fun b => 2^(b-1)+1)).prod
  let h := 2^(c-s.length)
  let e := if s.length=3 then s.headD 1-1 else 0
  ⟨c+s.sum+e,(q-1)*h+max p h,p*(2^c)⟩

def allFees := [fee 0 [],fee 2 [],fee 3 [],
  fee 2 [2],fee 2 [3],fee 3 [2],fee 3 [3],
  fee 2 [2,2],fee 2 [2,3],fee 2 [3,3],fee 3 [2,2],fee 3 [2,3],fee 3 [3,3],
  fee 3 [2,2,2],fee 3 [2,2,3],fee 3 [2,3,3],fee 3 [3,3,3]]

def evenPrice (p : Price) := p.units % 2 == 0
def enough (p : Price) :=
  decide (p.den > 0 ∧ 2^(p.units/2)*p.num ≥ target (p.units/2)*p.den)
def pair (p q : Price) : Price := ⟨p.units+q.units,p.num*q.num,p.den*q.den⟩
def whole := allFees.filter evenPrice
def half := allFees.filter (fun p => !evenPrice p)

theorem sizes : whole.length=10 ∧ half.length=7 := by decide
theorem singlePrices : whole.all enough = true := by decide
theorem jointPrices : half.all (fun p => half.all (fun q => enough (pair p q))) = true := by decide

#print axioms restrict
#print axioms increase
#print axioms monotonous
#print axioms corners
#print axioms associate
#print axioms readBack
#print axioms injective
#print axioms sizes
#print axioms singlePrices
#print axioms jointPrices
end Stars
