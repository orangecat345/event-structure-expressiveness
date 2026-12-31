import Std
/-!
A truth-table proof for the finite directed graph step. One bit per assignment.
No native evaluation, no external oracle and no table of precomputed truth values.
The price vector, in contrast, is input to this lemma.
-/
namespace GateProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def full (n : Nat) : Nat := (1 <<< (2^n)) - 1

def index (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => index a n + if a n then 2^n else 0

theorem index_lt (a : Nat → Bool) (n : Nat) : index a n < 2^n := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    rw [index, Nat.pow_succ]
    split <;> omega

theorem testFull (n i : Nat) : (full n).testBit i = decide (i < 2^n) := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

def col (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x = n then full n <<< (2^n)
           else col x n ||| (col x n <<< (2^n))

theorem above (x n i : Nat) (h : 2^n ≤ i) : (col x n).testBit i = false := by
  induction n generalizing i with
  | zero => simp [col]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have aux : 2^n ≤ i - 2^n := by omega
    rw [col]
    split
    · simp [Nat.testBit_shiftLeft,testFull, Nat.not_lt.mpr aux]
    · simp [Nat.testBit_or,Nat.testBit_shiftLeft,ih i (by omega),ih _ aux]

theorem atIndex (x n : Nat) (a : Nat → Bool) :
    (col x n).testBit (index a n) = (if x < n then a x else false) := by
  induction n with
  | zero => simp [col]
  | succ n ih =>
    have sm := index_lt a n
    rw [col, index]
    by_cases e : x=n
    · subst x
      cases a n
      · simp [Nat.testBit_shiftLeft,Nat.not_le.mpr sm]
      · simp [Nat.testBit_shiftLeft,testFull,sm]
    · have aux : x < n+1 ↔ x < n := by omega
      simp only [e, ite_false, Nat.testBit_or, Nat.testBit_shiftLeft, aux]
      cases a n
      · simp [Nat.not_le.mpr sm, ih]
      · simp [above x n _ (Nat.le_add_left _ _),ih]

inductive F where
  | atom : Nat → F
  | yes : F
  | neg : F → F
  | both : F → F → F
  | any : F → F → F

def holds (n : Nat) (a : Nat → Bool) : F → Bool
  | .atom x => if x < n then a x else false
  | .yes => true
  | .neg p => !(holds n a p)
  | .both p q => holds n a p && holds n a q
  | .any p q => holds n a p || holds n a q

def table (n : Nat) : F → Nat
  | .atom x => col x n
  | .yes => full n
  | .neg p => full n ^^^ table n p
  | .both p q => table n p &&& table n q
  | .any p q => table n p ||| table n q

theorem reflects (p : F) (n : Nat) (a : Nat → Bool) :
    (table n p).testBit (index a n) = holds n a p := by
  induction p with
  | atom x => exact atIndex x n a
  | yes => simp [holds,table,testFull,index_lt]
  | neg p ih => simp [holds,table,Nat.testBit_xor,testFull,index_lt,ih]
  | both p q ih jh => simp [holds,table,Nat.testBit_and,ih,jh]
  | any p q ih jh => simp [holds,table,Nat.testBit_or,ih,jh]

theorem certify (n : Nat) (p : F) (h : table n p = full n) (a : Nat → Bool) :
    holds n a p = true := by
  rw [← reflects, h, testFull, decide_eq_true (index_lt a n)]

#print axioms certify
end GateProof

namespace GateProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open F

-- Position x*(n-1)+y-[x<y] denotes the edge x->y. No loops.
def link (n x y : Nat) := atom (x*(n-1)+ (if x<y then y-1 else y))
def no : F := neg yes
def existsF (xs : List Nat) (p : Nat → F) := xs.foldr (fun i r => any (p i) r) no
def allF (xs : List F) := xs.foldr both yes
def rest (n i : Nat) := (List.range n).erase i
def cut (n i j : Nat) := (rest n i).erase j
def pairF (n : Nat) (p : Nat → Nat → F) :=
  existsF (List.range n) fun i => existsF (rest n i) fun j => p i j
def oneOf (n i : Nat) (l : List Nat) := existsF l (link n i)

-- At least two absent outgoing arrows at i.
def twoAbsent (n i : Nat) : F :=
  existsF (rest n i) fun j => both (neg (link n i j))
    (existsF (cut n i j) fun k => neg (link n i k))

def prices : List Nat := [
  78,78,78,78,78,77,77,81,78,77,78,78,78,81,78,81,
  78,77,77,81,78,77,77,81,77,79,77,81,78,81,77,81,
  78,78,77,78,77,77,79,81,77,77,77,77,81,81,81,81,
  78,78,81,81,78,77,81,81,81,81,81,81,81,81,81,81]

-- Shannon expansion of the graph-price predicate. First edge is the MSB.
def lookup (threshold : Nat) (k : Nat) : List F → F
  | [] => if threshold ≤ prices[k]?.getD 0 then yes else no
  | e :: r => any (both e (lookup threshold (2*k+1) r))
                   (both (neg e) (lookup threshold (2*k) r))
def triple (n threshold : Nat) : List Nat → F
  | [a,b,c] => lookup threshold 0
      [link n a b,link n a c,link n b a,link n b c,link n c a,link n c b]
  | _ => no

-- 81 is upward closed. Check this separately on all 64 masks.
def upward : Bool :=
  (List.range 64).all fun x => (List.range 64).all fun y =>
    if (x &&& y) = x ∧ prices[x]?.getD 0 = 81
    then prices[y]?.getD 0 == 81 else true
theorem up81 : upward = true := by decide +kernel

-- Either the whole digraph is empty, or one of the following holds:
--  * the remaining triple has price 81, even before adding arrows
--  * j points into it, and i has at most 2 outgoing arrows (price >=78)
--    or at most 3 outgoing arrows (price >=79).
def five : F :=
  any (neg (pairF 5 (link 5))) (pairF 5 fun i j =>
    let t := cut 5 i j
    any (triple 5 81 t) (both (oneOf 5 j t)
      (any (both (twoAbsent 5 i) (triple 5 78 t))
           (both (neg (allF ((rest 5 i).map (link 5 i)))) (triple 5 79 t)))))

-- Four weak roots. C = 89 - loss_i - asymmetry - 2*out_j
-- at an ordered pair of distinct indices. loss_i = 0,0,1,3.
def equalArrows : List Nat → F
  | [a,b] => let x := link 4 a b
             let y := link 4 b a
             any (both x y) (both (neg x) (neg y))
  | _ => no

def c88 : F := pairF 4 fun i j =>
  both (neg (oneOf 4 j (cut 4 i j)))
    (any (twoAbsent 4 i)
         (both (neg (allF ((rest 4 i).map (link 4 i)))) (equalArrows (cut 4 i j))))
def c87 : F := pairF 4 fun i j =>
  any (both (neg (oneOf 4 j (cut 4 i j))) (neg (allF ((rest 4 i).map (link 4 i)))))
      (both (twoAbsent 4 i) (equalArrows (cut 4 i j)))
def tailPrice (t : Nat) := existsF (List.range 4) fun i => triple 4 t (rest 4 i)
def four : F := any (tailPrice 81) (any c88 (both c87 (tailPrice 78)))

theorem frozenFour (a : Nat → Bool) : holds 12 a four = true :=
  certify 12 four (by decide +kernel) a
theorem allFive (a : Nat → Bool) : holds 20 a five = true :=
  certify 20 five (by decide +kernel) a

#print axioms up81
#print axioms frozenFour
#print axioms allFive
end GateProof
