import Std

/-!
A deterministic controller is queried only on legal plant moves. The plant
edge relation may be nondeterministic. The certificate is a relation on actual
codes, with no change of representation and no quotienting of codes.
-/
namespace ControllerAudit

variable {C S A O : Type}
structure Device (C S A O : Type) where
  resetCut : C
  resetCode : S
  legal : C → A → C → Prop
  next : S → A → Option S
  expected : C → O
  output : S → O

variable (D : Device C S A O)

inductive Reach : C → S → Prop where
  | start : Reach D.resetCut D.resetCode
  | fire {c d : C} {s t : S} {a : A} :
      Reach c s → D.legal c a d → D.next s a = some t → Reach d t

def Correct : Prop :=
  ∀ c s, Reach D c s → D.output s = D.expected c ∧
    ∀ a d, D.legal c a d → ∃ t, D.next s a = some t

structure Certificate (R : C → S → Prop) : Prop where
  start : R D.resetCut D.resetCode
  agree : ∀ c s, R c s → D.output s = D.expected c
  step : ∀ c s, R c s → ∀ a d, D.legal c a d →
    ∃ t, D.next s a = some t ∧ R d t

/-- Each cut can list at most k codes, indexed locally. -/
def Fits (k : Nat) (R : C → S → Prop) : Prop :=
  ∀ c, ∃ tag : S → Option (Fin k),
    (∀ s, R c s → tag s ≠ none) ∧
    (∀ x y, R c x → R c y → tag x = tag y → x = y)

theorem least {R : C → S → Prop} (r : Certificate D R) :
    ∀ c s, Reach D c s → R c s := by
  intro c s h
  induction h with
  | start => exact r.start
  | fire _ edge step ih =>
    obtain ⟨_, eq, mem⟩ := r.step _ _ ih _ _ edge
    cases Option.some.inj (eq.symm.trans step)
    exact mem

theorem sound {R : C → S → Prop} (r : Certificate D R) : Correct D := by
  intro c s h
  have mem := least D r c s h
  refine ⟨r.agree c s mem, ?_⟩
  intro a d edge
  obtain ⟨t, eq, _⟩ := r.step c s mem a d edge
  exact ⟨t, eq⟩

theorem complete (ok : Correct D) : Certificate D (Reach D) where
  start := .start
  agree c s h := (ok c s h).1
  step c s h a d edge := by
    obtain ⟨t, eq⟩ := (ok c s h).2 a d edge
    exact ⟨t, eq, .fire h edge eq⟩

/-- Exact equivalence for any budget, including zero. -/
theorem budget (k : Nat) :
    (∃ R, Certificate D R ∧ Fits k R) ↔ Correct D ∧ Fits k (Reach D) := by
  constructor
  · rintro ⟨R, r, size⟩
    refine ⟨sound D r, ?_⟩
    intro c
    obtain ⟨f, cover, inj⟩ := size c
    exact ⟨f, fun s h => cover s (least D r c s h),
      fun x y hx hy => inj x y (least D r c x hx) (least D r c y hy)⟩
  · rintro ⟨ok, width⟩
    exact ⟨Reach D, complete D ok, width⟩

theorem one_code (R : C → S → Prop) :
    Fits 1 R ↔ ∀ c x y, R c x → R c y → x = y := by
  constructor
  · intro h c x y hx hy
    obtain ⟨f, p, q⟩ := h c
    apply q x y hx hy
    cases ex : f x with
    | none => exact False.elim (p x hx ex)
    | some i =>
      cases ey : f y with
      | none => exact False.elim (p y hy ey)
      | some j => exact congrArg some (Subsingleton.elim i j)
  · intro h c
    exact ⟨fun _ => some 0, fun _ _ e => (by cases e), fun x y hx hy _ => h c x y hx hy⟩

/-- A finite unrolling may stop at a frontier. A frontier contained in the
checked relation discharges all obligations left by this particular unrolling. -/
theorem fold_frontier (R B : C → S → Prop)
    (root : R D.resetCut D.resetCode)
    (lab : ∀ c s, R c s → D.output s = D.expected c)
    (step : ∀ c s, R c s → ∀ a d, D.legal c a d →
      ∃ t, D.next s a = some t ∧ (R d t ∨ B d t))
    (fold : ∀ c s, B c s → R c s) : Certificate D R where
  start := root
  agree := lab
  step c s h a d e := by
    obtain ⟨t, eq, mem⟩ := step c s h a d e
    exact ⟨t, eq, mem.elim id (fold d t)⟩

/-- One representative per cut is sufficient only with a proof of closure
for this certificate form. Correctness alone need not imply a functional graph. -/
theorem functional (pick : C → S)
    (root : pick D.resetCut = D.resetCode)
    (lab : ∀ c, D.output (pick c) = D.expected c)
    (step : ∀ c a d, D.legal c a d → D.next (pick c) a = some (pick d)) :
    Correct D ∧ Fits 1 (Reach D) := by
  apply (budget D 1).mp
  refine ⟨fun c s => pick c = s, ⟨root, ?_, ?_⟩, ?_⟩
  · rintro c _ rfl
    exact lab c
  · rintro c _ rfl a d h
    exact ⟨pick d, step c a d h, rfl⟩
  · apply (one_code _).mpr
    exact fun _ _ _ hx hy => hx.symm.trans hy

/-!
Every old row must be assigned a single new code. Only realized transitions
place obligations on the recoding. A different legal prefix can justify each
implication. A chain of implications need not be a legal trace.
-/
def Used (s : S) (a : A) (t : S) : Prop :=
  ∃ c d, Reach D c s ∧ D.legal c a d ∧ D.next s a = some t

inductive Separate : S → S → Prop where
  | now {x y : S} : D.output x ≠ D.output y → Separate x y
  | force {x y u v : S} {a : A} :
      Used D x a u → Used D y a v → Separate u v → Separate x y

variable {T : Type}

theorem recode_ne (f : S → T) (out : T → O) (go : T → A → Option T)
    (lab : ∀ x, out (f x) = D.output x)
    (step : ∀ x a y, Used D x a y → go (f x) a = some (f y)) :
    ∀ x y, Separate D x y → f x ≠ f y := by
  intro x y w
  induction w with
  | now diff =>
    intro he
    exact diff ((lab _).symm.trans ((congrArg out he).trans (lab _)))
  | @force x y u v a p q _ ih =>
    intro he
    have hh := step x a u p
    rw [he, step y a v q] at hh
    exact ih (Option.some.inj hh.symm)

#print axioms least
#print axioms sound
#print axioms complete
#print axioms budget
#print axioms one_code
#print axioms fold_frontier
#print axioms functional
#print axioms recode_ne
end ControllerAudit
