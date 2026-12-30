import Std
namespace Spectrum.History.Counter

namespace Backtrack

variable {Index Label Row Q : Type}

/-- A tied support contains at most one complete regular class, so
    diagonal identifications on the resulting grids are impossible. -/
theorem grid_separates
    (proj : Index → Q → Row → Prop) (classOf : Index → Label → Row → Prop)
    (encode : (Index → Label) → Q)
    (contains : ∀ v i x, classOf i (v i) x → proj i (encode v) x)
    (pure : ∀ i q a b, (∀ x, classOf i a x → proj i q x) →
        (∀ x, classOf i b x → proj i q x) → a = b)
    (u v : Index → Label) (eq : encode u = encode v) : u = v := by
  funext i
  exact pure i (encode v) _ _ (eq ▸ contains u i) (contains v i)

/-- Eliminate all strict extensions with one common input each.
    The list of forbidden extensions and the tests are computed separately. -/
theorem no_extra {A : Type} (proj : Q → Row → Prop) (base : Q → Row → Prop)
    (legal : A → Row → Prop) (step : A → Row → Row) (update : A → Q → Q)
    (move : ∀ a q x, legal a x → proj q x → proj (update a q) (step a x))
    (block : ∀ q, (∃ x, proj q x ∧ ¬base q x) →
      ∃ a, ∀ t, ∃ x, proj q x ∧ legal a x ∧ ¬proj t (step a x)) :
    ∀ q x, proj q x → base q x := by
  intro q x h
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h'⟩ := block q ⟨x,h,no⟩
  obtain ⟨u,x',l,bad⟩ := h' (update a q)
  exact bad (move a q u l x')

/-- Common words from two co-coded regular corners impose distinct
    tags at a single physical tuple, by incompatibility of the partners. -/
theorem split_bits (R : Row → Q → Prop) (target : Row)
    (partner : (Index → Bool) → Row)
    (start : (Index → Bool) → Q) (post : (Index → Bool) → Q → Q)
    (live : ∀ b, R target (post b (start b)) ∧ R (partner b) (post b (start b)))
    (apart : ∀ b c q, R (partner b) q → R (partner c) q → ∀ i, b i = c i) :
    ∃ tag : (Index → Bool) → Q, (∀ b, R target (tag b)) ∧
      (∀ b c, tag b = tag c → b = c) := by
  refine ⟨fun b => post b (start b),fun b => (live b).1,?_⟩
  intro b c eq
  funext i
  change post b (start b) = post c (start c) at eq
  exact apart b c _ (live b).2 (eq.symm ▸ (live c).2) i

/-- For a transition enabled in a mixed state, manufacture an occurrence
    with the same local tag and a regular outside tuple. This forces
    the outside tag to survive the update. -/
theorem preserve_others {D B : Type} (R : Row → D → Label → B → Prop)
    (seen : Row → Label → Prop) (regular : D → B → Prop)
    (allTags : ∀ b, ∃ d, regular d b)
    (extend : ∀ x t d b, seen x t → regular d b → R x d t b)
    (rigid : ∀ y d s b c, regular d b → R y d s c → c = b)
    (next : Label → B → Label × B)
    (x y : Row) (t : Label) (b : B)
    (move : ∀ d, R x d t b → R y d (next t b).1 (next t b).2)
    (atX : seen x t) : (next t b).2 = b := by
  obtain ⟨d,h⟩ := allTags b
  exact rigid _ _ _ _ _ h (move _ (extend _ _ _ _ atX h))

/-- A mixed occurrence of a tag propagates across every regular
    context by a core path in the other axes. -/
theorem vary_context {D B : Type} (R : Row → D → Label → B → Prop)
    (reg : D → B → Prop)
    (path : ∀ x d e s t v, reg d t → reg e v → R x d s t → R x e s v)
    {x d s t} (h : reg d t) (a : R x d s t) :
    ∀ e v, reg e v → R x e s v :=
  fun e v he => path x d e s t v h he a

/-- W maps bijectively to Z by the first deletion. A B-tag cannot also
    be a leaf. The map sending W to Z and fixing Z is injective on B. -/
theorem bound_B (Z W B : Label → Prop) (drop : Label → Label)
    (admit : ∀ b, B b → Z b ∨ W b)
    (lands : ∀ b, W b → Z (drop b))
    (fix : ∀ b, Z b → drop b = b)
    (sep : ∀ b, B b → W b → ¬ B (drop b))
    (inj : ∀ b c, W b → W c → drop b = drop c → b = c) :
    (∀ b, B b → Z (drop b)) ∧
    (∀ b c, B b → B c → drop b = drop c → b = c) := by
  constructor
  · intro b hb
    rcases admit _ hb with z|w
    · exact (fix b z).symm ▸ z
    · exact lands _ w
  · intro b c hb hc h
    rcases admit _ hb with zb|wb <;> rcases admit _ hc with zc|wc
    · exact (fix _ zb).symm.trans (h.trans (fix _ zc))
    · exact False.elim (sep _ hc wc ((h.symm.trans (fix _ zb)).symm ▸ hb))
    · exact False.elim (sep _ hb wb ((h.trans (fix _ zc)).symm ▸ hc))
    · exact inj _ _ wb wc h

/-- One of four forward and two reverse schedules realizes every pair. -/
theorem six_schedules :
    ∀ i j : Fin 6,
      j.val = i.val ∨ j.val = (i.val+1)%6 ∨ j.val = (i.val+2)%6 ∨
      j.val = (i.val+3)%6 ∨ i.val = (j.val+1)%6 ∨ i.val = (j.val+2)%6 := by decide

theorem benchmark :
    50^3=(125000:Nat) ∧ 52^3=(140608:Nat) ∧
    125000 < (2516:Nat)*52 ∧ 2516*52 ≤ (2:Nat)^17 ∧
    2^17 < (140608:Nat) ∧ 2^3=(8:Nat) ∧ 6^3=(216:Nat) := by decide

end Backtrack
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Backtrack.grid_separates
#print axioms Spectrum.History.Counter.Backtrack.no_extra
#print axioms Spectrum.History.Counter.Backtrack.split_bits
#print axioms Spectrum.History.Counter.Backtrack.preserve_others
#print axioms Spectrum.History.Counter.Backtrack.vary_context
#print axioms Spectrum.History.Counter.Backtrack.bound_B
#print axioms Spectrum.History.Counter.Backtrack.six_schedules
#print axioms Spectrum.History.Counter.Backtrack.benchmark
