import Late
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

variable {B C : Type}
abbrev Pattern (J : Type) := J → Prop

noncomputable def tally (rows : List B) (f : B → Pattern J)
    (P : Pattern J → Prop) : Nat :=
  (rows.map fun b => if P (f b) then 1 else 0).sum

def accepts (need : List J) (avoid v : Pattern J) :=
  (∀ i, i ∈ need → v i) ∧ ∀ i, avoid i → ¬ v i

noncomputable def query (rows : List B) (f : B → Pattern J)
    (avoid : Pattern J) := tally rows f (accepts [] avoid)

omit [DecidableEq J] in
theorem split_first (r : List B) (f : B → Pattern J)
    (i : J) (l : List J) (a : Pattern J) :
    tally r f (accepts (i::l) a)+tally r f (accepts l (fun k=> k=i ∨ a k))=
    tally r f (accepts l a) := by
  induction r with
  | nil => simp [tally]
  | cons b r ih =>
    have yes : accepts (i::l) a (f b) ↔ f b i ∧ accepts l a (f b) := by
      simp [accepts];grind
    have no : accepts l (fun k=> k=i ∨ a k) (f b) ↔ ¬ f b i ∧ accepts l a (f b) := by
      simp [accepts];grind
    unfold tally at *
    simp only [List.map_cons,List.sum_cons,yes,no]
    by_cases hit : f b i <;> simp [hit] <;> omega

omit [DecidableEq J] in
theorem mixed (r : List B) (f : B → Pattern J) (s : List C) (g : C → Pattern J)
    (eq : ∀ a, query r f a=query s g a) (l : List J) (a : Pattern J) :
    tally r f (accepts l a)=tally s g (accepts l a) := by
  induction l generalizing a with
  | nil => exact eq a
  | cons i l ih =>
    have x:=split_first r f i l a
    have y:=split_first s g i l a
    rw [ih,ih] at x
    omega

omit [DecidableEq J] in
theorem identify (r : List B) (f : B → Pattern J) (s : List C) (g : C → Pattern J)
    (eq : ∀ a, query r f a=query s g a)
    (l : List J) (all' : ∀ i, i ∈ l) (target : Pattern J) :
    tally r f (fun v=>v=target)=tally s g (fun v=>v=target) := by
  let need := l.filter (fun i => decide (target i))
  have test : accepts need (fun i => ¬target i)=(fun v => v=target) := by
    funext v
    apply propext
    simp [accepts,need,all']
    constructor
    · intro h
      funext i
      apply propext
      grind
    · rintro rfl
      simp
  rw [←test]
  exact mixed r f s g eq need _

end WM.Slice
#print axioms WM.Slice.split_first
#print axioms WM.Slice.mixed
#print axioms WM.Slice.identify

