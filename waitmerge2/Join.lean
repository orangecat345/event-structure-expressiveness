import Std

/- Independent facts for a two-input join. No axiom about a cell library,
   no checked link from this file to any Verilog implementation. -/
namespace WaitMerge2

/-- A persistent readiness output has at least three distinguishable states.
    In particular it cannot be implemented by a single Boolean bit. The
    second arrival may be arbitrarily far away. -/
theorem needTwo (init first both : Bool) (ready stepJ : Bool → Bool)
    (r0 : ready init = false) (rI : ready first = false)
    (rB : ready both = true)
    (fresh : ready (stepJ init) = false)
    (late : ready (stepJ first) = true) : False := by
  have a : init ≠ first := by
    intro h
    rw [h, late] at fresh
    contradiction
  have b : init ≠ both := by
    intro h
    rw [h, rB] at r0
    contradiction
  have c : first ≠ both := by
    intro h
    rw [h, rB] at rI
    contradiction
  cases init <;> cases first <;> cases both <;> simp_all

/-- With one private zero-initialized bit per input, no cross-writes,
    and a readout tested at the four legal cuts, both marks must set and
    the readout table on those marks is forced. -/
theorem privateUnique (i j : Bool) (r : Bool → Bool → Bool)
    (start : r false false = false) (oneI : r i false = false)
    (oneJ : r false j = false) (allIn : r i j = true) :
    i = true ∧ j = true ∧ ∀ a b, r a b = (a && b) := by
  have hi : i = true := by cases i <;> simp_all
  have hj : j = true := by cases j <;> simp_all
  refine ⟨hi,hj,?_⟩
  subst i; subst j
  intro a b
  cases a <;> cases b <;> assumption

structure Flags where
  i : Bool
  j : Bool
  deriving DecidableEq, Repr

def empty : Flags := ⟨false,false⟩
def full : Flags := ⟨true,true⟩
def armed (s : Flags) : Bool := s.i && s.j
def putI (s : Flags) : Flags := {s with i := true}
def putJ (s : Flags) : Flags := {s with j := true}
def rise (s t : Flags) : Nat := if !armed s && armed t then 1 else 0

theorem commute (s : Flags) : putJ (putI s) = putI (putJ s) := by rfl

inductive Order where
 | ij | ji | together
 deriving DecidableEq, Repr

def step (s : Flags) (o : Order) : Flags × Nat :=
  match o with
  | .ij => (putJ (putI s), rise s (putI s) + rise (putI s) (putJ (putI s)))
  | .ji => (putI (putJ s), rise s (putJ s) + rise (putJ s) (putI (putJ s)))
  | .together => (full, rise s full)

theorem perRound (o : Order) : step empty o = (full,1) := by cases o <;> rfl

def release (_s : Flags) : Flags := empty

def run (s : Flags) : List Order → Flags × Nat
  | [] => (s,0)
  | o :: rest =>
     let u := step s o
     let v := run (release u.1) rest
     (v.1, u.2 + v.2)

theorem allRounds (xs : List Order) : run empty xs = (empty,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [run, perRound, release, ih, Nat.add_comm]

/-- Integer instants. D = common transport delay, w = equal positive
    pulse length, s = skew. ACK later than both windows. -/
def sourcePulse (s w t : Nat) : Prop := t < w ∨ (s ≤ t ∧ t < s + w)
def old (D w s t : Nat) : Prop :=
  s ≤ t ∧ ((D ≤ t ∧ t < D+w) ∨ (s+D ≤ t ∧ t < s+D+w))
def moved (D w s t : Nat) : Prop :=
  ∃ u : Nat, t = u+D ∧ s ≤ u ∧ sourcePulse s w u
def split (p : Nat → Prop) : Prop :=
  ∃ a b c : Nat, a < b ∧ b < c ∧ p a ∧ ¬p b ∧ p c

theorem oldSplit (D w s : Nat) (hw : 0 < w) :
    split (old D w s) ↔ w < s ∧ s < D + w := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,ha,hb,hc⟩
    unfold old at *
    omega
  · intro h
    refine ⟨max D s, D+w, s+D, ?_⟩
    unfold old
    omega

theorem movedSingle (D w s t : Nat) :
    moved D w s t ↔ s+D ≤ t ∧ t < s+D+w := by
  constructor
  · rintro ⟨u,h,g,p⟩
    unfold sourcePulse at p
    omega
  · intro h
    refine ⟨t-D, ?_⟩
    unfold sourcePulse
    omega

theorem movedOnce (D w s : Nat) (hw : 0 < w) :
    (∃ t, moved D w s t) ∧ ¬split (moved D w s) := by
  refine ⟨⟨s+D, (movedSingle ..).2 (by omega)⟩,?_⟩
  rintro ⟨a,b,c,h,k,ha,hb,hc⟩
  rw [movedSingle] at ha hb hc
  omega

/-- A self-shaped notification is a rising-edge detector with a positive
    delay P. H measures the time from assertion to effective reset of the
    aligned join. ACK may truncate a pulse. -/
def shaped (a H P t : Nat) : Prop :=
  a ≤ t ∧ t < a+H ∧ ¬ (a+P ≤ t ∧ t < a+P+H)

theorem shapedWindow (a H P t : Nat) :
    shaped a H P t ↔ a ≤ t ∧ t < a + min H P := by
  unfold shaped
  omega

/-- Conditional necessity. With acknowledgement-independent toggles the
    join output cannot be a stateless Boolean function of the two phases:
    10 occurs both in the first half of an IJ and a later JI round. -/
theorem phaseNeedsHistory (r : Bool → Bool → Bool)
    (even : r true false = false) (odd : r true false = true) : False := by
  rw [even] at odd
  contradiction

def ce (i j z : Bool) := if i == j then i else z

theorem cForced (f : Bool → Bool → Bool → Bool)
    (agree : ∀ a z, f a a z = a)
    (wait : ∀ a b z, a ≠ b → f a b z = z) :
    ∀ a b z, f a b z = ce a b z := by
  intro a b z
  by_cases h : a = b
  · subst b; simp [ce, agree]
  · simp [ce, h, wait a b z h]

end WaitMerge2
#print axioms WaitMerge2.needTwo
#print axioms WaitMerge2.privateUnique
#print axioms WaitMerge2.allRounds
#print axioms WaitMerge2.oldSplit
#print axioms WaitMerge2.movedOnce
#print axioms WaitMerge2.shapedWindow
#print axioms WaitMerge2.cForced
