import Std
/-!
Single-transition cancellation model, integer time. The two flags remain
set until the last delayed input has expired. A positive transition that
would mature at time b survives a closing event exactly at b. A pending
negative transition behaves in the same way.
-/
namespace PulseWindows

/-- a,b are the early path's rise and fall relative to its own input.
j is the amount by which that input precedes the later input.
k is the later marker's arrival, s,t the later path interval.
r is the early data arc, v the marker arc, f the early falling arc.
u,g belong to the later path, h,l are receiver minimum high and low. -/
structure Pair where
  a : Int
  b : Int
  j : Int
  k : Int
  s : Int
  t : Int
  r : Int
  v : Int
  f : Int
  u : Int
  g : Int
  h : Int
  l : Int

variable (p : Pair)

def earlyOn := if p.k ≤ p.a - p.j then p.a - p.j + p.r else p.k + p.v
def earlyOff := p.b - p.j + p.f
def lateOn := p.s + p.u
def lateOff := p.t + p.g

/-- Sufficient geometry for a live first path before clipping and a
    complete later pulse. When a path starts exactly at k we use its
    rising arc. The two interval tests will not depend on this tie. -/
structure Ready : Prop where
  order : 0 ≤ p.j
  marker : p.k < p.s
  ends : p.a - p.j < p.t
  rises : 0 < p.r ∧ 0 < p.v ∧ 0 < p.f ∧ 0 < p.u ∧ 0 < p.g
  limits : 0 < p.h ∧ 0 < p.l
  aLong : p.a + max p.r p.v ≤ p.b
  aHigh : p.a + max p.r p.v + p.h ≤ p.b + p.f
  bLong : p.s + p.u ≤ p.t
  bHigh : p.s + p.u + p.h ≤ p.t + p.g

/-- Actual two ordered high intervals in the pending-edge model.
    The first must survive its own falling input, and that falling
    transition must mature before the later high input can cancel it. -/
def Two :=
  earlyOn p ≤ p.b - p.j ∧ earlyOff p ≤ p.s ∧ lateOn p ≤ p.t
def Clean :=
  Two p ∧ earlyOn p + p.h ≤ earlyOff p ∧
  earlyOff p + p.l ≤ lateOn p ∧ lateOn p + p.h ≤ lateOff p

def start := p.b - p.s + p.f
def finish := p.b - p.k - p.v
def left := start p + max 0 (p.l - p.u)
def right := finish p - max 0 (p.h - p.f)

theorem clip (q : Ready p) :
    earlyOn p ≤ p.b - p.j ↔ p.k + p.v ≤ p.b - p.j := by
  have h := q.aLong
  unfold earlyOn
  split <;> omega

theorem high (q : Ready p) :
    earlyOn p + p.h ≤ earlyOff p ↔ p.k + p.v + p.h ≤ earlyOff p := by
  have h := q.aHigh
  unfold earlyOn earlyOff
  split <;> omega

theorem two_iff (q : Ready p) : Two p ↔ start p ≤ p.j ∧ p.j ≤ finish p := by
  unfold Two
  rw [clip p q]
  have late := q.bLong
  unfold earlyOff lateOn start finish
  omega

theorem clean_iff (q : Ready p) : Clean p ↔ left p ≤ p.j ∧ p.j ≤ right p := by
  unfold Clean
  rw [two_iff p q, high p q]
  have late := q.bHigh
  unfold earlyOff lateOn lateOff left right start finish
  omega

theorem uncertain_iff (q : Ready p) :
    Two p ∧ ¬ Clean p ↔ start p ≤ p.j ∧ p.j ≤ finish p ∧
                         (p.j < left p ∨ right p < p.j) := by
  rw [two_iff p q,clean_iff p q]
  omega

theorem disjoint (q : Ready p) (two : Two p) :
    p.a-p.j < p.b-p.j ∧ p.k < p.b-p.j ∧ p.b-p.j < p.s ∧
    earlyOn p < earlyOff p ∧ earlyOff p < lateOn p ∧ lateOn p < lateOff p := by
  obtain ⟨a,b,c⟩ := two
  have r := q.rises
  have d := q.aLong
  have f := (clip p q).mp a
  unfold earlyOff at *
  unfold lateOn lateOff at *
  omega

/-- The number of integer points in either closed window at nonnegative
    shifts is bounded by the expression using the clipped left endpoint. -/
def count (lo hi : Int) : Nat := (hi - max 0 lo + 1).toNat
theorem count_positive (lo hi : Int) :
    0 < count lo hi ↔ ∃ j : Int, 0 ≤ j ∧ lo ≤ j ∧ j ≤ hi := by
  unfold count
  constructor
  · intro h
    exact ⟨max 0 lo,by omega⟩
  · rintro ⟨j,h⟩
    omega

theorem noTwo (q : Ready p) (h : count (start p) (finish p) = 0) : ¬ Two p := by
  intro x
  obtain ⟨a,b⟩ := (two_iff p q).mp x
  have h1 := (count_positive _ _).mpr ⟨p.j,q.order,a,b⟩
  omega

/-- At the same angle the radius of the clean window is independent
    of the duration of the first input (away from zero clipping). -/
theorem translate (d : Int) :
    let w := {p with b := p.b + d}
    start w = start p + d ∧ finish w = finish p + d ∧
    left w = left p + d ∧ right w = right p + d := by
  dsimp [start,finish,left,right]
  omega

#print axioms clip
#print axioms high
#print axioms two_iff
#print axioms clean_iff
#print axioms uncertain_iff
#print axioms disjoint
#print axioms count_positive
#print axioms noTwo
#print axioms translate
end PulseWindows
