import Semantics

namespace WM
variable {I : Type}
abbrev Code (I : Type) := Act I → Bool
def unpack (x : Code I) : State I :=
  ⟨fun i => x (.input i) ^^ x .post, x .back ^^ x .post⟩
def pack (s : State I) (q : Bool) : Code I
  | .input i => s.got i ^^ q
  | .post => q
  | .back => s.busy ^^ q

@[simp] theorem unpack_pack (s : State I) (q : Bool) : unpack (pack s q)=s := by
  cases s with
  | mk g b =>
    simp [unpack,pack]
    <;> try exact funext (fun i => by cases g i <;> cases q <;> rfl)
    <;> try (cases b <;> cases q <;> rfl)

@[simp] theorem pack_unpack (x : Code I) : pack (unpack x) (x .post)=x := by
  funext a
  cases a with
  | input i => cases h : x (.input i) <;> cases g : x .post <;> simp [pack,unpack,h,g]
  | post => rfl
  | back => cases h : x .back <;> cases g : x .post <;> simp [pack,unpack,h,g]

open scoped Classical
/-- The C-element's stable next value, with an optional additional input ¬a. -/
noncomputable def muller (withAck : Bool) (x : Code I) : Bool :=
  if x .post then decide ((∃ i, x (.input i) = true) ∨ (withAck=true ∧ x .back=false))
  else decide ((∀ i, x (.input i) = true) ∧ (withAck=true → x .back=false))

theorem flip_iff (ack : Bool) (x : Code I) :
    muller ack x ≠ x .post ↔
    (∀ i, (unpack x).got i=true) ∧ (ack=true → (unpack x).busy=false) := by
  cases t : x .post <;> cases ack <;> simp [muller,unpack,t]

theorem exact_with_ack (e : I → Bool) (x : Code I) :
    muller true x ≠ x .post ↔ Enabled e (unpack x) .post := by
  simp [flip_iff,Enabled]

/-- Criterion valid for any restricted legal domain of phase observations. -/
theorem drop_criterion (e : I → Bool) (D : Code I → Prop) :
    (∀ x, D x → (muller false x ≠ x .post ↔ Enabled e (unpack x) .post)) ↔
    (∀ x, D x → (∀ i, (unpack x).got i=true) → (unpack x).busy=false) := by
  simp only [flip_iff,Enabled,Bool.false_eq_true,false_implies,and_true]
  constructor
  · intro h x d f; exact ((h x d).mp f).2
  · intro h x d; exact ⟨fun f => ⟨f,h x d f⟩,And.left⟩

theorem drop_iff (e : I → Bool) :
    (∀ x, Valid e (unpack x) →
      (muller false x ≠ x .post ↔ Enabled e (unpack x) .post)) ↔
    ∃ i, e i=false := by
  rw [drop_criterion]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have early : ∀ i, e i=true := by simpa using bad
    let x := pack (I:=I) ⟨fun _ => true,true⟩ false
    have f : Valid e (unpack x) := by simp [x,Valid,early]
    have v := h x f (by simp [x])
    simp [x] at v
  · rintro ⟨i,hi⟩ x ok all
    cases b : (unpack x).busy with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hi.symm.trans (ok i b (all i))))

/-- The minimal acknowledgement observation is a property of the truth
    table itself. Arbitrary Boolean circuits without the ack also fail. -/
theorem invisible_ack (e : I → Bool) (early : ∀ i, e i=true) (q : Bool) :
    ∃ x y : Code I, Valid e (unpack x) ∧ Valid e (unpack y) ∧
      x .post = q ∧ y .post = q ∧ (∀ i, x (.input i)=y (.input i)) ∧
      Enabled e (unpack x) .post ∧ ¬Enabled e (unpack y) .post := by
  refine ⟨pack full q,pack ⟨fun _ => true,true⟩ q,?_⟩
  simp [Valid,early,Enabled,full,free,pack]

theorem next_unique (ack : Bool) (x : Code I) (y : Bool)
    (law : y ≠ x .post ↔ (∀ i, (unpack x).got i=true) ∧
        (ack=true → (unpack x).busy=false)) : y=muller ack x := by
  rw [←flip_iff] at law
  cases y <;> cases h : x .post <;> cases k : muller ack x <;> simp_all

variable [DecidableEq I]
theorem essential (e : I → Bool) (i : I) (q : Bool) :
    ∃ x y : Code I, Valid e (unpack x) ∧ Valid e (unpack y) ∧
      x .post=q ∧ (∀ a, a≠.input i → x a=y a) ∧
      Enabled e (unpack x) .post ∧ ¬Enabled e (unpack y) .post := by
  refine ⟨pack full q,pack (free (fun j => decide (j≠i))) q,?_⟩
  simp only [unpack_pack]
  refine ⟨by simp [Valid,full,free],by simp [Valid,free],rfl,?_,by simp [Enabled,full,free],?_⟩
  · intro a ne; cases a <;> simp_all [pack,full,free]
  · intro h
    have f := h.1 i
    simp [free] at f

def toggle (x : Code I) (a : Act I) : Code I :=
  fun b => if b=a then !x b else x b

theorem toggle_step (x : Code I) (a : Act I) (e : I → Bool)
    (h : Enabled e (unpack x) a) :
    unpack (toggle x a) = next (unpack x) a := by
  cases a with
  | input i =>
    simp only [unpack,toggle,next,State.mk.injEq]
    refine ⟨funext ?_,by simp⟩
    intro j
    by_cases hj : j=i
    · subst j
      have h0 : (x (.input i) ^^ x .post) = false := h.1
      cases t : x (.input i) <;> cases p : x .post <;> simp_all [put]
    · simp [hj,put]
  | post =>
    simp only [unpack,toggle,next,wait0,State.mk.injEq]
    constructor
    · funext i
      have h0 : (x (.input i) ^^ x .post) = true := h.1 i
      cases t : x (.input i) <;> cases p : x .post <;> simp_all
    · have h0 : (x .back ^^ x .post) = false := h.2
      cases t : x .back <;> cases p : x .post <;> simp_all
  | back =>
    simp only [unpack,toggle,next,free,State.mk.injEq]
    have h0 : (x .back ^^ x .post) = true := h
    cases t : x .back <;> cases p : x .post <;> simp_all

namespace Machine
variable {e : I → Bool} (m : Machine e (Code I))
def Owned : Prop :=
  ∀ s x a, m.live s x → Enabled e s a → ∀ b, b≠a → m.update x a b=x b

theorem forced (own : m.Owned) {s x a} (h : m.live s x) (k : Enabled e s a) :
    m.update x a=toggle x a := by
  funext b
  by_cases eq : b=a
  · subst b
    have ne : m.update x a a ≠ x a := by
      intro same
      apply m.distinct h k
      funext j
      by_cases hj : j=a
      · subst j; exact same
      · exact own _ _ _ h k _ hj
    cases u : m.update x a a <;> cases v : x a <;> simp_all [toggle]
  · simp [toggle,eq,own _ _ _ h k _ eq]

inductive Run : State I → Code I → Prop where
  | init : Run empty m.root
  | step {s x a} : Run s x → Enabled e s a → Run (next s a) (m.update x a)

theorem reconstruct (own : m.Owned) (rst : m.root=fun _ => false)
    {s x} (run : m.Run s x) : m.live s x ∧ unpack x=s := by
  induction run with
  | init => exact ⟨m.init,by rw [rst];rfl⟩
  | @step s x a _ k ih =>
    refine ⟨m.move ih.1 k,?_⟩
    rw [m.forced own ih.1 k,toggle_step x a e (by rw [ih.2];exact k),ih.2]

theorem decision (own : m.Owned) (rst : m.root=fun _ => false)
    {s x} (run : m.Run s x) :
    (m.allow x .post ↔ muller true x ≠ x .post) ∧
    ((∃ i, e i=false) → (m.allow x .post ↔ muller false x ≠ x .post)) := by
  obtain ⟨h,he⟩ := m.reconstruct own rst run
  have ok := m.valid h
  rw [←he] at ok
  rw [m.correct h,←he,exact_with_ack e]
  exact ⟨Iff.rfl,fun l => ((drop_iff e).mpr l x ok).symm⟩
end Machine
end WM
#print axioms WM.drop_iff
#print axioms WM.essential
#print axioms WM.invisible_ack
#print axioms WM.Machine.forced
#print axioms WM.Machine.decision

