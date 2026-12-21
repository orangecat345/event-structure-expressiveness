import Std

namespace Multi

-- The same four update functions are used at both initial codes.
-- a=0, b=1, c=2, d=3. Entries never read for legal transitions are arbitrary.
def step (z e : Nat) : Nat :=
  match e with
  | 0 => if z=3 then 4 else if z=4 then 2 else 0
  | 1 => if z=1 then 3 else if z=2 then 4 else if z=4 then 0 else 2
  | _ => if z=0 then 2 else 3

def guard (z : Nat) (h : List Nat) (e : Nat) : Bool :=
  match e with
  | 0 => h.contains 2 || h.contains 3
  | 1 => !(h.contains 3)
  | 2 => z==0 || z==1 || z==4
  | _ => !(h.contains 0) && (z==0 || z==1)

def histories : List (List Nat) :=
  [[],[1],[3],[3,0],[3,0,2],[2],[2,0],[2,1],[2,0,1],[2,1,0]]

def checkWord (h : List Nat) : Bool :=
  let x := h.foldl step 0
  let y := h.foldl step 1
  (x < 5) && (y < 5) && (x != y) &&
    [0,1].all fun i =>
      [0,1,2,3].all fun e =>
        (h.contains e) || (guard (h.foldl step i) h e == histories.contains (h ++ [e]))

theorem two_start : histories.all checkWord = true ∧
    [2,0,1].foldl step 0 = [2,1,0].foldl step 0 ∧
    [2,0,1].foldl step 1 = [2,1,0].foldl step 1 := by decide

-- Distinct endpoint codes must have distinct codes at any common ancestor.
-- suffix is the deterministic action along one fixed continuation.
theorem ancestor_inj {I K : Type} (z : I → K) (suffix : K → K)
    (h : Function.Injective (fun i => suffix (z i))) :
    Function.Injective z := by
  intro a b eq
  exact h (congrArg suffix eq)

-- A history here is already a swap class. The two relations are
-- conflicting guard answers and pairs of arcs using the same update key.
structure Diagram (H : Type) where
  bad : H → H → Prop
  sameKey : H → H → H → H → Prop

variable {H J R K : Type}

def Valid (D : Diagram H) (z : R → H → K) : Prop :=
  (∀ r s i j, D.bad i j → z r i ≠ z s j) ∧
  (∀ r s i j u v, D.sameKey i j u v → z r i = z s u → z r j = z s v)

def Large {I : Type} (f : I → K) (n : Nat) : Prop :=
  ∃ pick : Fin n → I, Function.Injective (fun a => f (pick a))

def Bound (D : Diagram H) (k n : Nat) : Prop :=
  ∀ {I Z : Type} (z : I → H → Z), Valid D z →
    (∀ h, Large (fun r => z r h) k) →
    Large (fun t : I × H => z t.1 t.2) n

-- z is indexed by start and by the pair of classes. Both directions
-- share the same table across observations of the other component.
theorem nested {A : Diagram H} {B : Diagram J} {k m n : Nat}
    (z : R → H → J → K)
    (ha : Valid A (fun (t : R × J) x => z t.1 x t.2))
    (hb : Valid B (fun (t : R × H) y => z t.1 t.2 y))
    (many : ∀ x y, Large (fun r => z r x y) k)
    (left : Bound A m n) (right : Bound B k m) :
    Large (fun t : (R × J) × H => z t.1.1 t.2 t.1.2) n := by
  apply left _ ha
  intro x
  have slice : Valid B (fun r y => z r x y) := by
    constructor
    · intro r s
      exact hb.1 (r,x) (s,x)
    · intro r s
      exact hb.2 (r,x) (s,x)
  exact right _ slice (many x)

theorem product_price (k cost p q r s : Nat) (x y : Nat → Nat)
    (nested_bound : x (y k) ≤ cost)
    (hx : ∀ n, p*n ≤ q*x n) (hy : ∀ n, r*n ≤ s*y n) :
    (p*r)*k ≤ (q*s)*cost := by
  calc
    _ = p*(r*k) := by rw [Nat.mul_assoc]
    _ ≤ p*(s*y k) := Nat.mul_le_mul_left _ (hy k)
    _ = s*(p*y k) := by rw [Nat.mul_left_comm]
    _ ≤ s*(q*x (y k)) := Nat.mul_le_mul_left _ (hx _)
    _ ≤ s*(q*cost) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ nested_bound)
    _ = _ := by rw [Nat.mul_left_comm,Nat.mul_assoc]

theorem rounded (k low : Nat) (h : 5*k ≤ 2*low)
    (upper : low ≤ 5*(k/2)+3*(k%2)) : low = (5*k+1)/2 := by omega

#print axioms two_start
#print axioms ancestor_inj
#print axioms nested
#print axioms product_price
#print axioms rounded
end Multi
