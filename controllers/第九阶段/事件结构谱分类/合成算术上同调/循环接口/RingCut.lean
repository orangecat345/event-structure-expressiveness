import ReturnCost
namespace Spectrum.History.Counter

namespace RingCut
open ReturnCost
variable {I A : Type}
set_option maxHeartbeats 700000

def wall (L : A → I → Prop) (X : I → Prop) (Y : A → Prop) (i : I) :=
  X i ∨ blocked L Y i

def empty (Y : A → Prop) : Prop := ∀ a, ¬ Y a
def free (W R : I → Prop) (i : I) := ¬ W i ∧ ¬ R i
def fire (X R : I → Prop) (Y : A → Prop) : Prop :=
  empty Y ∧ ∀ i, X i ∨ R i

/-- The common returns C may be taken first. A common set R of registrations
    follows them. Exact output consists of registration and fire permissions. -/
def indist (L : A → I → Prop) (X X' : I → Prop) (Y Y' : A → Prop) : Prop :=
  ∀ C : A → Prop, (∀ a, C a → Y a ∧ Y' a) →
  ∀ R : I → Prop, (∀ i, R i → ¬ wall L X (drop Y C) i ∧ ¬ wall L X' (drop Y' C) i) →
    (∀ i, free (wall L X (drop Y C)) R i ↔ free (wall L X' (drop Y' C)) R i) ∧
    (fire X R (drop Y C) ↔ fire X' R (drop Y' C))

theorem restore {L : A → I → Prop} {X X' : I → Prop} {Y Y' C : A → Prop} {i : I}
    (sub : ∀ a, C a → Y a)
    (s : wall L X (drop Y Y') i → wall L X' (drop Y' Y) i) :
    wall L X (drop Y C) i → wall L X' (drop Y' C) i := by
  intro h
  have m : wall L X' (drop Y' Y) i → wall L X' (drop Y' C) i := by
    rintro (e|⟨a,⟨ha,ne⟩,t⟩)
    · exact Or.inl e
    · exact Or.inr ⟨a,⟨ha,fun e => ne (sub _ e)⟩,t⟩
  rcases h with e|⟨a,⟨ha,ne⟩,t⟩
  · exact m (s (Or.inl e))
  by_cases u : Y' a
  · exact Or.inr ⟨a,⟨u,ne⟩,t⟩
  · exact m (s (Or.inr ⟨a,⟨ha,u⟩,t⟩))

theorem clear {Y Y' C : A → Prop}
    (s : empty (drop Y Y') → empty (drop Y' Y))
    (c : ∀ a, C a → Y' a) : empty (drop Y C) → empty (drop Y' C) := by
  intro h a e
  apply s (fun b k => h b ⟨k.1,fun hc => k.2 (c b hc)⟩) a
  exact ⟨e.1,fun v => h a ⟨v,e.2⟩⟩

theorem walls_when_empty {L : A → I → Prop} {X : I → Prop} {Y : A → Prop}
    (e : empty Y) (i : I) : wall L X Y i ↔ X i := by
  constructor
  · rintro (h|⟨a,v,_⟩)
    · exact h
    exact (e a v).elim
  · exact Or.inl

theorem full_test (L : A → I → Prop) (X X' : I → Prop) (Y Y' : A → Prop) :
    indist L X X' Y Y' ↔
      (∀ i, wall L X (drop Y Y') i ↔ wall L X' (drop Y' Y) i) ∧
      (empty (drop Y Y') ↔ empty (drop Y' Y)) := by
  classical
  constructor
  · intro s
    specialize s (fun a => Y a ∧ Y' a) (fun _ e => e)
    have p : drop Y (fun a => Y a ∧ Y' a) = drop Y Y' := by
      funext a
      unfold drop
      exact propext ⟨fun h => ⟨h.1,fun b => h.2 ⟨h.1,b⟩⟩,fun h => ⟨h.1,fun b => h.2 b.2⟩⟩
    have q : drop Y' (fun a => Y a ∧ Y' a) = drop Y' Y := by
      funext a
      unfold drop
      exact propext ⟨fun h => ⟨h.1,fun b => h.2 ⟨b,h.1⟩⟩,fun h => ⟨h.1,fun b => h.2 b.1⟩⟩
    rw [p,q] at s
    have h := (s (fun _ => False) (fun _ e => e.elim)).1
    simp only [free,not_false_eq_true,and_true] at h
    have r : ∀ i, wall L X (drop Y Y') i ↔ wall L X' (drop Y' Y) i := by
      intro i
      specialize h i
      exact ⟨fun a => Classical.byContradiction (fun b => h.mpr b a),
             fun a => Classical.byContradiction (fun b => h.mp b a)⟩
    refine ⟨r,?_⟩
    have f := (s (fun i => ¬wall L X (drop Y Y') i)
      (fun i e => ⟨e,fun h => e ((r i).mpr h)⟩)).2
    constructor
    · intro e
      apply (f.mp ⟨e,fun i => ?_⟩).1
      change X i ∨ ¬ wall L X (drop Y Y') i
      rw [walls_when_empty e]
      exact Classical.em _
    · intro e
      apply (f.mpr ⟨e,fun i => ?_⟩).1
      change X' i ∨ ¬ wall L X (drop Y Y') i
      rw [r i,walls_when_empty e]
      exact Classical.em _
  · rintro ⟨h,t⟩ C c R _
    have w : ∀ i, wall L X (drop Y C) i ↔ wall L X' (drop Y' C) i := fun i =>
      ⟨restore (fun a u => (c a u).1) (h i).mp,
       restore (fun a u => (c a u).2) (h i).mpr⟩
    have e : empty (drop Y C) ↔ empty (drop Y' C) :=
      ⟨clear t.mp (fun a u => (c a u).2), clear t.mpr (fun a u => (c a u).1)⟩
    constructor
    · intro i
      unfold free
      rw [w i]
    constructor
    · rintro ⟨v,f⟩
      refine ⟨e.mp v,fun i => ?_⟩
      rw [← walls_when_empty (L:=L) (X:=X') (e.mp v) i,← w i,walls_when_empty v]
      exact f i
    · rintro ⟨v,f⟩
      refine ⟨e.mpr v,fun i => ?_⟩
      rw [← walls_when_empty (L:=L) (X:=X) (e.mpr v) i,w i,walls_when_empty v]
      exact f i

/-- A completed registration slice with no pending returns is separated
    from every open slice with no registrations at all. -/
theorem separated (L : A → I → Prop) (X : I → Prop) (Y : A → Prop) (h : ∃ i, X i) :
    ¬ indist L X (fun _ => False) (fun _ => False) Y := by
  intro t
  obtain ⟨a,e⟩ := (full_test _ _ _ _ _).mp t
  obtain ⟨i,r⟩ := h
  have u := e.mp (fun _ z => z.1)
  exact (walls_when_empty u i).mp ((a i).mp (Or.inl r))

theorem three_copies (m e : Nat) (hm : 119528 ≤ m) (m' : m ≤ 50^3)
    (he : 133249 ≤ e) (e' : e ≤ 52^3) :
    2^16 < m ∧ m ≤ 2^17 ∧ 2^17 < e ∧ e ≤ 2^18 := by omega

theorem threshold (p : Nat) (A : 2^17 < p) :
    50^2*52 ≤ 2^17 ∧ 2^17 < 50*52^2 ∧ 2^17 < p := by omega
end RingCut
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.RingCut.restore
#print axioms Spectrum.History.Counter.RingCut.clear
#print axioms Spectrum.History.Counter.RingCut.walls_when_empty
#print axioms Spectrum.History.Counter.RingCut.full_test
#print axioms Spectrum.History.Counter.RingCut.separated
#print axioms Spectrum.History.Counter.RingCut.three_copies
#print axioms Spectrum.History.Counter.RingCut.threshold
