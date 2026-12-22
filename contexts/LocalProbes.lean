import Std

namespace LocalProbes

/-- The initial code and a positive multi-choice answer both use true. -/
inductive Offer where
  | a | b | c | e
  deriving DecidableEq

open Offer

def cross (q seenC : Bool) (act : Offer) : Bool :=
  !q && (act == e || (act == b && !seenC))

theorem first (x : Offer) : cross true false x = false := by
  cases x <;> rfl

/-- A fresh probe has seen b and the second gate. If there is a
second choice, it must be c or e. Both legal orders give its answer. -/
theorem queried (right : Offer) (allowed : right=c ∨ right=e) :
    cross (cross true false b) false right = decide (right=e) ∧
    cross (cross true false right) (decide (right=c)) b = decide (right=e) := by
  rcases allowed with h | h <;> subst right <;> decide

theorem record :
    cross (cross true false a) false e ≠ cross (cross true false e) false a := by
  decide

/-- first=initial code when no choices have happened yet. In the
queried branch all ordinary choices are of type a, with visible d+. -/
def ordinary (seenControl : Bool) : Nat → Bool → Bool
  | 0, q => q
  | _+1, _ => seenControl

def control (q : Bool) := !q

theorem ordinary_step (flag q : Bool) (n : Nat) :
    ordinary flag (n+1) q = flag := rfl

theorem without_control (n : Nat) (hne : 0<n) :
    ordinary false n true = false := by
  cases n <;> simp_all [ordinary]

theorem control_present (before after : Nat) (hne : 0<before+after) :
    ordinary true after (control (ordinary false before true)) = true := by
  cases after <;> cases before <;> simp_all [ordinary,control]

theorem only_control : control true = false := rfl

/-- Distinct single choices and the corresponding single-gate test
force one further code. The gate need not be the same in other runs. -/
theorem count {Q : Type} (gate : Q) (single all : List Q) (p : Q → Bool)
    (nd : single.Nodup) (g : gate ∈ all) (sub : single ⊆ all)
    (yes : p gate = true) (no : ∀ z ∈ single, p z = false) :
    single.length+1 ≤ all.length := by
  have h : gate ∉ single := by
    intro a
    have u := no gate a
    simp [yes] at u
  have clean : (gate::single).Nodup := List.nodup_cons.mpr ⟨h,nd⟩
  have aux : gate::single ⊆ all := by
    intro q mem
    rcases List.mem_cons.mp mem with eq | m
    · exact eq.symm ▸ g
    · exact sub m
  simpa using clean.length_le_of_subset aux

/-- One fresh binary decision per factor separates the entire cube,
independently of confluence and the shape of the code. -/
theorem independent {J Q : Type} (code : (J → Bool) → Q) (read : J → Q → Bool)
    (correct : ∀ x j, read j (code x) = x j) :
    ∀ x y, code x = code y → x = y := by
  intro x y eq
  funext j
  rw [← correct x j, eq, correct]

#print axioms queried
#print axioms control_present
#print axioms count
#print axioms independent
end LocalProbes
