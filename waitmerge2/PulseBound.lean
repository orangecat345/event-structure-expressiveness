import Std

/- Time is an arbitrary integer tick (1 ps in the VCS audit). The inequalities
   below are symbolic. They require no finite grid of request skews. -/
namespace WM2Bound

/-- A lane with no retained mark would make two legal continuations
    indistinguishable after its pulse has ended. No persistent ready pin
    is needed for this lower bound. A, B can be arbitrary private memories. -/
theorem separate {A B : Type} (a0 a1 : A) (b0 b1 : B)
    (onI onJ : A → B → Bool)
    (i0 : onI a0 b0 = false) (i1 : onI a0 b1 = true)
    (j0 : onJ a0 b0 = false) (j1 : onJ a1 b0 = true) :
    a0 ≠ a1 ∧ b0 ≠ b1 := by
  constructor
  · intro h
    rw [h, j1] at j0
    contradiction
  · intro h
    rw [h, i1] at i0
    contradiction

/-- Inputs rise at a,b. Their marks arrive c,d ticks later. The two local
    pulses have widths p,q. Both marks stay set until the pulses have ended. -/
def admitted (a b c d p q t : Nat) : Prop :=
  a+c ≤ t ∧ b+d ≤ t ∧ ((a ≤ t ∧ t < a+p) ∨ (b ≤ t ∧ t < b+q))

theorem singleWindow (a b c d p q t : Nat) :
    admitted a b c d p q t ↔ max (a+c) (b+d) ≤ t ∧ t < max (a+p) (b+q) := by
  unfold admitted
  omega

theorem overlapBound (a b c d p q k : Nat) (left : c+k ≤ p) (right : d+k ≤ q) :
    max (a+c) (b+d) + k ≤ max (a+p) (b+q) := by omega

theorem contiguous (a b c d p q l m r : Nat)
    (lm : l ≤ m) (mr : m ≤ r)
    (lo : admitted a b c d p q l) (hi : admitted a b c d p q r) :
    admitted a b c d p q m := by
  rw [singleWindow] at lo hi ⊢
  omega

/-- Conditional bounded edge-delay model. An accepted rise is propagated
    after r ticks, a fall after f ticks. Width minHigh is a check at the
    receiving CK. The lower bound remains valid with unequal pulse widths,
    mark latencies, arbitrary skew and independent delay extremes.
    The external cell model must guarantee propagation (no inertial rejection). -/
theorem receiver (a b c d p q r f minHigh C W R F : Nat)
    (c0 : c ≤ C) (c1 : d ≤ C) (w0 : W ≤ p) (w1 : W ≤ q)
    (lateRise : r ≤ R) (earlyFall : F ≤ f)
    (feasible : C + R + minHigh ≤ W + F) :
    max (a+c) (b+d) + r + minHigh ≤ max (a+p) (b+q) + f := by omega

/-- An explicit sufficient guard for a gate modeled by rejection at its
    own rising delay. A two-stage guard checks the second input separately. -/
theorem passesTwo (a b c d p q r₁ f₁ r₂ C W R₁ F₁ R₂ : Nat)
    (c0 : c ≤ C) (c1 : d ≤ C) (w0 : W ≤ p) (w1 : W ≤ q)
    (h1 : r₁ ≤ R₁) (h2 : F₁ ≤ f₁) (h3 : r₂ ≤ R₂)
    (g1 : C + R₁ < W) (g2 : C + R₁ + R₂ < W + F₁) :
    max (a+c) (b+d) + r₁ < max (a+p) (b+q) ∧
    max (a+c) (b+d) + r₁ + r₂ < max (a+p) (b+q) + f₁ := by omega

/-- Stable flags imply no need to know which lane was earlier. -/
theorem swap (a b c d p q t : Nat) :
    admitted a b c d p q t ↔ admitted b a d c q p t := by
  simp only [singleWindow]
  omega

end WM2Bound
#print axioms WM2Bound.separate
#print axioms WM2Bound.singleWindow
#print axioms WM2Bound.overlapBound
#print axioms WM2Bound.contiguous
#print axioms WM2Bound.receiver
#print axioms WM2Bound.passesTwo
#print axioms WM2Bound.swap
