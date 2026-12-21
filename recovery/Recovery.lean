import Std
namespace Recovery

variable {Q : Type} [DecidableEq Q]

-- Strengthen mere two-slot coverage by returning a witness in this very fibre.
theorem same_background (E D : List Q) (a b : Q → Q)
    (dis : ∀ d ∈ D, ∀ e ∈ E, a d ≠ b e)
    (apart : ∀ d ∈ D, a d ∉ D)
    (x : Q) (hx : x ∉ E) (hz : b x ∉ E)
    (sq : a (b x) = b (a x)) :
    ∃ u, u ∈ [b x,x,a x] ∧ u ∉ E ∧ u ∉ D ∧
      (a (b x) = a u ∨ a (b x) = (if b u ∈ D then b (a u) else b u)) := by
  by_cases z : b x ∈ D
  · have ht : a x ∉ E := fun t => dis (b x) z (a x) t sq
    by_cases t : a x ∈ D
    · have no : x ∉ D := fun h => apart x h t
      exact ⟨x,by simp,hx,no,Or.inr (by rw [ite_eq_left z,sq])⟩
    · have no : b (a x) ∉ D := by rw [← sq]; exact apart (b x) z
      exact ⟨a x,by simp,ht,t,Or.inr (by rw [ite_eq_right no,sq])⟩
  · exact ⟨b x,by simp,hz,z,Or.inl rfl⟩

-- Z uses three anchors. db and b have opposite fresh c answers.
theorem same_background_Z (E D C B A T : List Q) (a b : Q → Q)
    (x t f : Q) (hx : x ∈ A) (ht : t ∈ T)
    (bx : b x = f) (at' : a t = f)
    (be : ∀ e ∈ E, b e ∈ B) (ad : ∀ d ∈ D, a d ∈ A)
    (badB : ∀ u ∈ B, u ∉ E ∧ u ∉ D ∧ u ∉ T)
    (badA : ∀ u ∈ A, u ∉ C ∧ u ∉ D)
    (badT : ∀ u ∈ T, u ∉ E ∧ u ∉ C) :
    ∃ u, u ∈ [x,t,f] ∧ u ∉ E ∧ u ∉ D ∧ u ∉ C ∧
      (f = b u ∨ f = (if u ∈ T then a u else u)) := by
  by_cases xe : x ∈ E
  · by_cases td : t ∈ D
    · have fb : f ∈ B := bx ▸ be x xe
      have fa : f ∈ A := at' ▸ ad t td
      exact ⟨f,by simp,(badB f fb).1,(badB f fb).2.1,(badA f fa).1,
        Or.inr (by rw [ite_eq_right (badB f fb).2.2])⟩
    · exact ⟨t,by simp,(badT t ht).1,td,(badT t ht).2,
        Or.inr (by rw [ite_eq_left ht,at'])⟩
  · exact ⟨x,by simp,xe,(badA x hx).2,(badA x hx).1,Or.inl bx.symm⟩

-- none denotes a special coordinate, some j denotes an ordinary anchor.
variable {I A : Type}

theorem sandwich (label readout : I → Option A) (first : I)
    (witness : readout first = none)
    (keep : ∀ i a, label i = some a → readout i = some a) :
    readout first = none ∧ ∀ i, readout i = none → label i = none := by
  refine ⟨witness, ?_⟩
  intro i h
  cases e : label i with
  | none => rfl
  | some a => rw [keep i a e] at h; contradiction

def hidden (label readout : I → Option A) (i : I) : Prop :=
  label i = none ∧ readout i ≠ none

theorem decode (label left readout : I → Option A)
    (keep : ∀ i a, label i = some a → readout i = some a)
    (also : ∀ i a, left i = some a → readout i = some a)
    (eq : ∀ i, hidden label readout i ↔ hidden left readout i) :
    label = left := by
  funext i
  cases e : label i with
  | none =>
    cases f : left i with
    | none => rfl
    | some b =>
      have h : hidden label readout i := ⟨e,by rw [also i b f]; simp⟩
      have h' := ((eq i).mp h).1
      rw [f] at h'
      contradiction
  | some a =>
    cases f : left i with
    | none =>
      have h : hidden left readout i := ⟨f,by rw [keep i a e]; simp⟩
      have h' := ((eq i).mpr h).1
      rw [e] at h'
      contradiction
    | some b => exact (keep i a e).symm.trans (also i b f)

-- The trace of the proof contains only finite arithmetic here.
theorem split (k u : Nat) (hu : u ≤ k) :
    9*u ≤ 8*k ∨ 9*(k-u) ≤ k := by omega

theorem one_line_X :
    1000 * (2 * 16^9 + 9 * 16^8) > 2551 * 16^9 + 2000 * 9^9 := by decide

theorem one_line_Z :
    1000 * (3 * 16^9 + 9 * 16^8) > 3545 * 16^9 + 3000 * 9^9 := by decide

#print axioms same_background
#print axioms same_background_Z
#print axioms sandwich
#print axioms decode
#print axioms split
#print axioms one_line_X
#print axioms one_line_Z
end Recovery
