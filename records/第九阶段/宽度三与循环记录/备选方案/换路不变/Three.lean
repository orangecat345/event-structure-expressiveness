import Std

namespace Pick
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/- Four letters, six two-element lists. Bits are in increasing order.
   A card (i,i,j) is encoded by the directed arrow i -> j. -/
abbrev Row := Nat × Nat × Nat
def choices : List Nat := [3,5,9,6,10,12]
def orders : List Row := choices.flatMap fun a =>
  choices.flatMap fun b => choices.map fun c => (a,b,c)
def sorted : List Row := orders.filter fun (a,b,c) =>
  choices.idxOf a ≤ choices.idxOf b && choices.idxOf b ≤ choices.idxOf c
def arrows := (List.range 4).flatMap fun a =>
  ((List.range 4).filter fun b => a != b).map fun b => (a,b)

def hit (d w : Row) : Bool :=
  d.1.testBit w.1 && d.2.1.testBit w.2.1 && d.2.2.testBit w.2.2
def equalPick (d w : Row) : Bool :=
  hit d w && (d.1 != d.2.1 || w.1 == w.2.1) &&
  (d.1 != d.2.2 || w.1 == w.2.2) && (d.2.1 != d.2.2 || w.2.1 == w.2.2)
def arc (a b : Nat) : List Row := [(a,a,b),(a,b,a),(b,a,a)]
def cover (d : Row) : Nat :=
  (arrows.zipIdx.map fun (e,k) => if (arc e.1 e.2).any (equalPick d) then 2^k else 0).sum
def repeatRows : List Nat := [54,1728,389,2584,3075,360]
def pathRows : List Nat := [29,198,43,1542,240,1584,323,2565,408,2944,3112,3392]

theorem arrow_table :
    ((sorted.filter fun (a,b,c) => a == b && b &&& c == 0 ||
      b == c && a &&& c == 0).map cover = repeatRows) ∧
    ((sorted.filter fun (a,b,c) => a != b && b != c &&
      (a &&& b &&& c == 0) && (a ||| b ||| c == 15)).map cover = pathRows) := by
  decide

def many (s : Nat) := ((List.range 12).filter fun i => s.testBit i).length
def solves (s : Nat) (l : List Nat) := l.all fun m => (s &&& m) != 0
def quality (s : Nat) : Bool :=
  !(solves s repeatRows) || (many s ≥ 3 && (many s ≥ 5 || !(solves s pathRows)))

theorem four_arrows : (List.range 4096).all quality = true := by decide
theorem shape_lower (s constants triples : Nat) (rangeS : s < 4096)
    (same : 3 ≤ constants) (rep : solves s repeatRows = true)
    (path : triples=0 → solves s pathRows = true) :
    18 ≤ constants + 3*many s + 6*triples := by
  have h := List.all_eq_true.mp four_arrows s (List.mem_range.mpr rangeS)
  simp [quality,rep] at h
  by_cases t : triples=0
  · have p := path t
    simp [p] at h
    omega
  · omega

def whole : List Row :=
  [(0,0,0),(2,2,2),(3,3,3)] ++ arc 1 0 ++ arc 1 2 ++
  [(0,2,3),(0,3,2),(2,0,3),(2,3,0),(3,0,2),(3,2,0)]
def strict : List Row :=
  [(0,0,0),(2,2,2),(3,3,3)] ++ arc 0 1 ++ arc 0 2 ++ arc 1 0 ++ arc 2 1 ++ arc 3 1
def closed (l : List Row) : Bool :=
  l.all fun (a,b,c) => l.contains (b,a,c) && l.contains (a,c,b)
theorem cover_whole :
    whole.length=15 ∧ whole.Nodup ∧ closed whole = true ∧
    orders.all (fun d => whole.any (hit d)) = true := by decide
theorem cover_strict :
    strict.length=18 ∧ strict.Nodup ∧ closed strict = true ∧
    orders.all (fun d => strict.any (equalPick d)) = true := by decide
theorem bits : 2^3 < 15 ∧ 15 ≤ 2^4 ∧ 2^4 < 18 ∧ 18 ≤ 2^5 := by decide

#print axioms arrow_table
#print axioms four_arrows
#print axioms shape_lower
#print axioms cover_whole
#print axioms cover_strict
#print axioms bits
end Pick
