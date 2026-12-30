import Std
namespace Spectrum.History.Counter
namespace LayerPrice

variable {X C E : Type}

/-- An observed step is either a plant transition (possibly preserving
    the physical state) or a step of an independent environment. -/
structure Observed (X C : Type) where
  start : X
  init : C
  supp : C → X → Prop
  step : X → C → X → C → Prop
  jump : X → C → C → Prop
  initial : supp init start
  stepEnds : ∀ {x c y d}, supp c x → step x c y d → supp d y
  mono : ∀ {x c d}, jump x c d → ∀ u, supp c u → supp d u

variable {G : Observed X C}

inductive Run (G : Observed X C) : X → C → Prop where
| zero : Run G G.start G.init
| act : Run G x c → G.step x c y d → Run G y d
| env : Run G x c → G.jump x c d → Run G x d

theorem attainable {x : X} {c : C} (p : Run G x c) : G.supp c x := by
  induction p with
  | zero => exact G.initial
  | act _ h ih => exact G.stepEnds ih h
  | env _ h ih => exact G.mono h _ ih

/-- Remove an arbitrarily long final string of environment steps.
    The last physical destination support was a subset of the current one. -/
theorem entrance {x : X} {c : C} (p : Run G x c) (h : x ≠ G.start) :
    ∃ y a b, Run G y a ∧ G.step y a x b ∧ (∀ z, G.supp b z → G.supp c z) := by
  induction p with
  | zero => exact (h rfl).elim
  | act q g _ => exact ⟨_,_,_,q,g,fun _ u => u⟩
  | env _ g ih =>
    obtain ⟨y,a,b,t,r,m⟩ := ih h
    exact ⟨y,a,b,t,r,fun z k => G.mono g z (m z k)⟩

/-- A column of the construction. A clean code is one which does not
    place a blocker into the same destination row as the marked x. -/
structure Column (G : Observed X C) (x z : X) (row : X → Prop)
    (clean pay : C → Prop) : Prop where
  fresh : x ≠ G.start
  marked : z ≠ G.start
  lastStep : ∀ y a b, Run G y a → G.step y a z b → y = x
  source : ∀ y a b c, Run G y a → G.step y a x b →
    (∀ t, G.supp b t → G.supp c t) → clean c →
    pay a ∨ (∀ t, row t → G.supp c t)

variable {x z : X} {row : X → Prop} {clean pay : C → Prop}

theorem sourceOrCost (a : Column G x z row clean pay) {c : C} (p : Run G x c)
    (q : clean c) :
    (∃ d y, Run G y d ∧ pay d) ∨ (∀ t, row t → G.supp c t) := by
  obtain ⟨y,u,v,r,s,t⟩ := entrance p a.fresh
  rcases a.source _ _ _ _ r s t q with m|n
  · exact .inl ⟨_,_,r,m⟩
  · exact .inr n

theorem paidOrAll (a : Column G x z row clean pay)
    (no : ¬ ∃ d y, Run G y d ∧ pay d) (c : C) (p : Run G x c) (q : clean c) :
    ∀ t, row t → G.supp c t := (sourceOrCost a p q).resolve_left no

theorem markerSource (a : Column G x z row clean pay)
    {c : C} (p : Run G z c)
    (noBlocker : ∀ u v, Run G x u → G.step x u z v →
      (∀ t, G.supp v t → G.supp c t) → clean u) :
    ∃ u, Run G x u ∧ clean u := by
  obtain ⟨y,u,v,r,s,t⟩ := entrance p a.marked
  have g := a.lastStep _ _ _ r s
  subst y
  exact ⟨u,r,noBlocker _ _ r s t⟩

theorem ownOrShared (a : Column G x z row clean pay)
    {c : C} (p : Run G z c)
    (noBlocker : ∀ u v, Run G x u → G.step x u z v →
      (∀ t, G.supp v t → G.supp c t) → clean u) :
    (∃ d y, Run G y d ∧ pay d) ∨
      (∃ u, Run G x u ∧ clean u ∧ (∀ t, row t → G.supp u t)) := by
  obtain ⟨u,r,s⟩ := markerSource a p noBlocker
  rcases sourceOrCost a r s with k|k
  · exact .inl k
  · exact .inr ⟨_,r,s,k⟩

end LayerPrice
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LayerPrice.attainable
#print axioms Spectrum.History.Counter.LayerPrice.entrance
#print axioms Spectrum.History.Counter.LayerPrice.sourceOrCost
#print axioms Spectrum.History.Counter.LayerPrice.paidOrAll
#print axioms Spectrum.History.Counter.LayerPrice.markerSource
#print axioms Spectrum.History.Counter.LayerPrice.ownOrShared
