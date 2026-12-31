import Std

/- Atomic, one-use arrivals. Boolean normal forms and the separation and
   representative criteria. No time, payload, or simultaneous hardware. -/
namespace Bits
variable {I J A : Type}
def Action (mode on x : Bool) : Bool := if on then (if mode then true else !x) else x

def Exchange (f : I → Bool → Bool) : Prop :=
  ∀ i j : I, i ≠ j → f i (f j false) = f j (f i false)

theorem active (f : I → Bool → Bool) (h : Exchange f) (a : I) (start : f a false=true) :
    ∀ i x, f i x = Action (f a true) (f i false) x := by
  intro i x
  have e : f i true = f a (f i false) := by
    by_cases b : i=a
    · subst i; rw [start]
    · have q := h i a b; rw [start] at q; exact q
  cases x
  · cases u : f i false <;> cases f a true <;> rfl
  · cases u : f i false <;> simp [Action,e,u,start]

def run (f : I → Bool → Bool) : List I → Bool
| [] => false
| i::is => f i (run f is)

theorem inactive (f : I → Bool → Bool) (h : ∀ i, f i false=false) :
    ∀ xs, run f xs=false := by
  intro xs
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [run,ih,h]

theorem normal (f : I → Bool → Bool) (h : Exchange f) :
    ∃ b : Bool, ∀ xs, run f xs = run (fun i => Action b (f i false)) xs := by
  classical
  by_cases q : ∃ a, f a false = true
  · obtain ⟨a,ha⟩ := q
    refine ⟨f a true,?_⟩
    intro xs
    have e : f=(fun i => Action (f a true) (f i false)) := by
      funext i x; exact active f h a ha i x
    exact congrArg (fun g => run g xs) e
  · have u : ∀ i, f i false=false := by
      intro i
      cases k : f i false
      · rfl
      · exact False.elim (q ⟨i,k⟩)
    refine ⟨false,?_⟩
    intro xs
    rw [inactive f u]
    exact (inactive (fun i => Action false (f i false)) (by intro i; simp [u,Action]) xs).symm

theorem commute (b x u v : Bool) :
    Action b u (Action b v x) = Action b v (Action b u x) := by
  cases b <;> cases x <;> cases u <;> cases v <;> rfl

abbrev Mask (I : Type) := I → Prop
def plus (X B : Mask I) : Mask I := fun i => X i ∨ B i
def beneath (X Y : Mask I) : Prop := ∀ i, X i → Y i
def apart (X B : Mask I) : Prop := ∀ i, X i → ¬ B i
def someBit (X : Mask I) : Prop := ∃ i, X i
def light (G : J → Mask I) (M : Mask I) : J → Prop := fun j => beneath (G j) M
def detect (B : Mask I) (G : J → Mask I) (C : Mask I → Prop) : Prop :=
  ∀ X, C X → apart X B → someBit X → ∃ j, beneath (G j) (plus X B)
def clear (B : Mask I) (G : J → Mask I) (p : Mask I → A) : Prop :=
  ∀ X, apart X B → someBit X →
   (p (plus X B),light G (plus X B)) ≠ (p B,light G B)

/- B is empty for the lamp, or the singleton {i} when arrival i is fixed.
   The premise pK supplies only equality of parity signatures, so no
   linear algebra package or enumeration of matrices is required. -/
theorem separate (B : Mask I) (G : J → Mask I) (p : Mask I → A) (C : Mask I → Prop)
    (wide : ∀ j, ¬ beneath (G j) B)
    (pK : ∀ X, apart X B → (p (plus X B) = p B ↔ C X)) :
    clear B G p ↔ detect B G C := by
  constructor
  · intro h X ker dis ne
    apply Classical.byContradiction; intro no
    apply h X dis ne
    apply Prod.ext
    · exact (pK X dis).mpr ker
    · apply funext; intro j; apply propext
      constructor
      · intro t; exact False.elim (no ⟨j,t⟩)
      · intro t; exact False.elim (wide j t)
  · intro h X dis ne eq
    have k : C X := (pK X dis).mp (congrArg Prod.fst eq)
    obtain ⟨j,hj⟩ := h X k dis ne
    have e : light G (plus X B) = light G B := congrArg Prod.snd eq
    exact wide j ((congrFun e j).mp hj)

def choiceOK (B : Mask I) (G : J → Mask I) (a : J → I) : Prop :=
  ∀ j, G j (a j) ∧ ¬ B (a j)
def inject (B : Mask I) (G : J → Mask I) (C : Mask I → Prop) : Prop :=
  ∀ a, choiceOK B G a → ∀ X, C X → apart X B → (∀ j, ¬ X (a j)) → ¬ someBit X

theorem transversal (B : Mask I) (G : J → Mask I) (C : Mask I → Prop) :
    detect B G C ↔ inject B G C := by
  classical
  constructor
  · intro d a good X ker dis blank ne
    obtain ⟨j,cover⟩ := d X ker dis ne
    exact (cover (a j) (good j).1).elim (blank j) (good j).2
  · intro h X ker dis ne
    apply Classical.byContradiction; intro no
    have existsBad (j : J) : ∃ i, G j i ∧ ¬ plus X B i := by
      apply Classical.byContradiction; intro none
      apply no
      refine ⟨j,?_⟩
      intro i hi
      apply Classical.byContradiction; intro miss
      exact none ⟨i,hi,miss⟩
    let a := fun j => Classical.choose (existsBad j)
    have spec (j) : G j (a j) ∧ ¬ plus X B (a j) := Classical.choose_spec (existsBad j)
    apply h a _ X ker dis _ ne
    · intro j; exact ⟨(spec j).1,fun q => (spec j).2 (.inr q)⟩
    · intro j q; exact (spec j).2 (.inl q)

theorem hidden (C : Mask I → Prop) (R : Mask I) (X : Mask I)
    (each : ∀ i, ¬ R i → ∀ Y, C Y → apart Y R → ¬ Y i → ¬ someBit Y)
    (ker : C X) (dis : apart X R) (ne : someBit X) :
    ∀ i, X i ↔ ¬ R i := by
  intro i
  constructor
  · exact dis i
  · intro out
    apply Classical.byContradiction; intro missing
    exact each i out X ker dis missing ne

#print axioms active
#print axioms inactive
#print axioms normal
#print axioms commute
#print axioms separate
#print axioms transversal
#print axioms hidden
end Bits
