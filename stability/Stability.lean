import Std
namespace Stability

inductive Loc | root | d | c | ca | cb | da | b | cab | cba
  deriving DecidableEq, Repr

inductive Tag | zero | one | star deriving DecidableEq, Repr
inductive Mark | refCase | later | now | past deriving DecidableEq, Repr
open Loc Tag Mark

-- v is the bit immediately before the batch. Old active bits already flipped.
def before (m : Mark) (v : Bool) : Loc :=
  match m with
  | refCase => if v then d else root
  | past    => if v then cb else ca
  | _       => if v then c else root

def act (s : Loc) (v : Bool) : Option Loc :=
  match v, s with
  | true, d => some da
  | true, c => some ca
  | false, root => some cb
  | _, _ => none

def bit (v : Bool) := if v then one else zero

-- Tag = zero for C and D, one for not C, star for C and not D.
-- Every test uses only obligations at fresh events.
def ok (s : Loc) (t : Tag) : Bool :=
  match s with
  | root => t == zero
  | d | b => t == one
  | c | cb => t != zero
  | da => t != one
  | _ => true

theorem initial (m : Mark) (v : Bool) (t : Tag)
    (h : m ≠ past) (admissible : ok (before m v) t) :
    decide (t ≠ zero) = v := by
  cases m <;> cases v <;> cases t <;> simp_all [ok,before]

theorem probe_legal (m : Mark) (v : Bool) (h : m ≠ past) :
    ∃ s, act (before m v) v = some s := by
  cases m <;> cases v <;> simp_all [act,before]

-- Applies to every hypothetical probe compatible with the previous batch set.
theorem probe_sound (m : Mark) (s : Loc)
    (fired : act (before m true) true = some s) (hit : ok s one) :
    m ≠ refCase := by
  rintro rfl
  simp [before,act] at fired
  subst s
  contradiction

def actual (m : Mark) (v : Bool) :=
  if m == now then (act (before m v) v).getD root else before m v

def flip (m : Mark) (v : Bool) := xor v (m == now)

def exception (m : Mark) (v : Bool) (t : Tag) : Bool :=
  if m == now then v && (t == one) else t != bit v

theorem exceptional_active (m : Mark) (v : Bool) (t : Tag)
    (adm : ok (actual m v) t) (err : exception m v t) : m ≠ refCase := by
  rintro rfl
  cases v <;> cases t <;> simp_all [actual,before,ok,exception,bit]

theorem star_set (m : Mark) (v : Bool) (t : Tag) :
    (t == star && !exception m v t) = (m == now && t == star) := by
  cases m <;> cases v <;> cases t <;> decide

theorem decode (m : Mark) (v : Bool) (t : Tag)
    (adm : ok (actual m v) t) (e : exception m v t = false)
    (normal : t ≠ star) : t = bit (flip m v) := by
  cases m <;> cases v <;> cases t <;>
    simp_all [actual,act,before,ok,exception,flip,bit]

def finish (v : Bool) : Loc → Option Loc
  | root => if v then none else some b
  | d => if v then some da else none
  | ca => if v then none else some cab
  | cb => if v then some cba else none
  | _ => none

def terminal (marked v : Bool) :=
  if marked then (if v then cba else cab) else (if v then da else b)

theorem end_legal (marked v : Bool) :
    finish v (before (if marked then past else refCase) v)
      = some (terminal marked v) := by cases marked <;> cases v <;> decide

theorem final_probe (marked v : Bool) (t : Tag)
    (adm : ok (terminal marked v) t) (bad : decide (t ≠ one) ≠ v) :
    marked = true := by
  cases marked <;> cases v <;> cases t <;> simp_all [ok,terminal]

-- The post-batch code is determined by the previous code and the chosen word,
-- even when the actual histories that reached the previous code differ.
theorem replay {Q A : Type} (delta : Q → A → Q) {q r : Q} {u v : List A}
    (same : q = r) (word : u = v) :
    u.foldl delta q = v.foldl delta r := by rw [same,word]

-- If two hypotheses share their previous code, V and past set, every
-- identified position must be active in both, even with a different batch.
theorem union_sound {I Q : Type} (q : Q) (v pastSet : I → Bool)
    (test : Q → (I → Bool) → (I → Bool) → I → Tag)
    (m : I → Mark)
    (sound : ∀ S : I → Bool, (∀ i, S i → pastSet i = false) →
      ∀ i, S i → ∀ s, act (before (m i) (v i)) (v i) = some s →
      ok s (test q v S i))
    (pastKnown : ∀ i, pastSet i = false → m i ≠ past)
    (i : I) (hv : v i = true)
    (hit : ∃ S : I → Bool, (∀ j, S j → pastSet j = false) ∧ S i ∧
      test q v S i = one) :
    m i ≠ refCase := by
  obtain ⟨S, legal, mem, reading⟩ := hit
  obtain ⟨s,hs⟩ := probe_legal _ (v i) (pastKnown i (legal i mem))
  have adm := sound S legal i mem s hs
  rw [reading] at adm
  rw [hv] at hs
  exact probe_sound _ _ hs adm

#print axioms initial
#print axioms probe_legal
#print axioms probe_sound
#print axioms exceptional_active
#print axioms star_set
#print axioms decode
#print axioms end_legal
#print axioms final_probe
#print axioms replay
#print axioms union_sound
end Stability
