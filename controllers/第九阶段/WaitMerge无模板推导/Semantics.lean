import Std
/- A stable controller. Only arrival, posting, and actual return are steps.
   Input signals not sampled at these boundaries are deliberately absent. -/
namespace WM
variable {I : Type} [DecidableEq I]

inductive Act (I : Type) where
  | input (i : I)
  | post
  | back
  deriving DecidableEq

structure State (I : Type) where
  got : I → Bool
  busy : Bool

def free (s : I → Bool) : State I := ⟨s,false⟩
def full : State I := free (fun _ => true)
def empty : State I := free (fun _ => false)
def wait0 : State I := ⟨fun _ => false,true⟩
def put (s : I → Bool) (i : I) := fun j => if j=i then true else s j
def Valid (e : I → Bool) (s : State I) :=
  ∀ i, s.busy = true → s.got i = true → e i = true

def Enabled (e : I → Bool) (s : State I) : Act I → Prop
  | .input i => s.got i = false ∧ (s.busy = false ∨ e i = true)
  | .post => (∀ i, s.got i = true) ∧ s.busy = false
  | .back => s.busy = true

def next (s : State I) : Act I → State I
  | .input i => ⟨put s.got i,s.busy⟩
  | .post => wait0
  | .back => free s.got

variable {e : I → Bool} {s : State I}

theorem closed {a : Act I} (ok : Valid e s) (h : Enabled e s a) :
    Valid e (next s a) := by
  cases a with
  | input i =>
    intro j z b
    by_cases hj : j=i
    · subst j
      exact h.2.resolve_left (by simp [show s.busy = true from z])
    · exact ok j z (by simpa [next,put,hj] using b)
  | post => simp [Valid,next,wait0]
  | back => simp [Valid,next,free]

omit [DecidableEq I] in
theorem separated {t : State I} (h : Valid e s) (k : Valid e t)
    (eq : ∀ a, Enabled e s a ↔ Enabled e t a) : s=t := by
  have b : s.busy=t.busy := by simpa [Enabled] using eq .back
  have p : s.got=t.got := by
    funext i
    have x := eq (.input i)
    simp only [Enabled,b] at x
    cases u : s.got i <;> cases v : t.got i <;> try rfl
    · cases z : t.busy
      · simp [u,v,z] at x
      · simp [u,v,z,k i z v] at x
    · cases z : t.busy
      · simp [u,v,z] at x
      · simp [u,v,z,h i (b.trans z) u] at x
  cases s; cases t; simp_all

/-- Any legal edge changes the semantic state. -/
theorem change {a : Act I} (h : Enabled e s a) : next s a ≠ s := by
  intro eq
  cases a with
  | input i =>
    have x := congrArg (fun u => u.got i) eq
    simp [next, put,h.1] at x
  | post =>
    have x := congrArg State.busy eq
    simp [next,wait0,h.2] at x
  | back =>
    have x := congrArg State.busy eq
    simp [next,free,show s.busy=true from h] at x

/-- Arbitrary encodings, including many codes for a semantic state.
    Exact enabled sets alone imply a decoder by 'separated'. -/
structure Machine (e : I → Bool) (Q : Type) where
  live : State I → Q → Prop
  root : Q
  init : live empty root
  valid : ∀ {s x}, live s x → Valid e s
  allow : Q → Act I → Prop
  correct : ∀ {s x}, live s x → ∀ a, allow x a ↔ Enabled e s a
  update : Q → Act I → Q
  move : ∀ {s x a}, live s x → Enabled e s a → live (next s a) (update x a)

namespace Machine
variable {Q : Type} (m : Machine e Q)

theorem unique {t : State I} {x : Q} (h : m.live s x) (k : m.live t x) : s=t :=
  separated (m.valid h) (m.valid k) (fun a => (m.correct h a).symm.trans (m.correct k a))

theorem distinct {a : Act I} {x : Q} (h : m.live s x) (k : Enabled e s a) :
    m.update x a ≠ x := by
  intro eq
  have u := m.move h k
  rw [eq] at u
  exact change k (m.unique u h)

/-- Fill any desired larger set at fixed occupancy. 'P' can be a fixed physical bit. -/
theorem fill {x : Q} {dst : I → Bool} (h : m.live s x)
    (sub : ∀ i, s.got i = true → dst i = true)
    (ok : Valid e ⟨dst,s.busy⟩) (P : Q → Prop) (px : P x)
    (keep : ∀ i, s.got i=false → dst i=true →
      ∀ u y, m.live u y → Enabled e u (.input i) → P y → P (m.update y (.input i)))
    (l : List I) (cover : ∀ i, s.got i=false → dst i=true → i ∈ l) :
    ∃ y, m.live ⟨dst,s.busy⟩ y ∧ P y := by
  induction l generalizing s x with
  | nil =>
    have eq : dst=s.got := by
      funext i
      cases a : s.got i <;> cases b : dst i <;> try rfl
      · exact False.elim (List.not_mem_nil (cover i a b))
      · exact b.symm.trans (sub i a)
    rw [eq]
    exact ⟨_,h,px⟩
  | cons i l ih =>
    by_cases w : s.got i=false ∧ dst i=true
    · have hi : Enabled e s (.input i) :=
        ⟨w.1,by cases z : s.busy with
                | false => exact Or.inl rfl
                | true => exact Or.inr (ok i z w.2)⟩
      refine ih (s:=next s (.input i)) (m.move h hi) ?_ ok (keep i w.1 w.2 _ _ h hi px) ?_ ?_
      · intro j hj
        by_cases ji : j=i
        · exact ji.symm ▸ w.2
        · exact sub j (by simpa [next,put,ji] using hj)
      · intro j hj
        have ji : j≠i := by intro he; simp [next,put,he] at hj
        exact keep j (by simpa [next,put,ji] using hj)
      · intro j hj dj
        have ji : j≠i := by intro he; simp [next,put,he] at hj
        exact (List.mem_cons.mp (cover j (by simpa [next,put,ji] using hj) dj)).resolve_left ji
    · refine ih h sub ok px keep ?_
      intro j hj dj
      exact (List.mem_cons.mp (cover j hj dj)).resolve_left (by
        intro ji; subst j; exact w ⟨hj,dj⟩)

end Machine
end WM
#print axioms WM.separated
#print axioms WM.Machine.fill

