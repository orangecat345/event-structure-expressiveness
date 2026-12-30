import Std
namespace Spectrum.History.Counter
namespace Early

variable {I X : Type}

/-- If two old masks must be identified by a set of chosen blocks, a
registration applied to them forces the two lifted singletons together. -/
theorem transfer {r : X → X → Prop} (t : X → X → Prop)
    (step : ∀ x y u v, r x y → t x u → t y v → r u v)
    {p q a b : X} (f : t p a) (g : t q b) (e : r p q) : r a b :=
  step p q a b e f g

def Trigger (D : (I → Prop) → Prop) (U : I → Prop) : Prop :=
  ∃ v, D v ∧ ∀ i, v i → U i

theorem mixedForbidden (D : (I → Prop) → Prop) (U A B : I → Prop) :
    (Trigger D U → ∀ j, U j → (A j ↔ B j)) ↔
    ¬ ∃ v j, D v ∧ (¬ (A j ↔ B j)) ∧ U j ∧ ∀ i, v i → U i := by
  constructor
  · rintro h ⟨v,j,d,f,g,w⟩
    exact f (h ⟨v,d,w⟩ j g)
  · intro h t j u
    apply Classical.byContradiction
    intro b
    obtain ⟨v,d,f⟩ := t
    exact h ⟨v,j,d,b,u,f⟩

theorem singleOwner (U A : I → Prop) :
    (∀ i j, U i → U j → A i → A j → i = j) ↔
    ¬ ∃ i j, i ≠ j ∧ A i ∧ A j ∧ U i ∧ U j := by
  constructor
  · rintro h ⟨i,j,n,a,b,c,d⟩
    exact n (h i j c d a b)
  · intro h i j a b c d
    exact Classical.byContradiction (fun e => h ⟨i,j,e,c,d,a,b⟩)

theorem targetOwner (U A B W : I → Prop) (g : I → I) :
    (∀ i j, U i → W i → U j → A j ∨ B j → j = g i) ↔
    ¬ ∃ i j, W i ∧ (A j ∨ B j) ∧ j ≠ g i ∧ U i ∧ U j := by
  constructor
  · rintro h ⟨i,j,d,z,n,a,b⟩
    exact n (h i j a d b z)
  · intro h i j a b c d
    exact Classical.byContradiction (fun e => h ⟨i,j,b,d,e,a,c⟩)

/-- A possible shared charge has to survive both predicates, not just one. -/
theorem reserved {base extra : X → Prop} {mass : X → Nat}
    (hi : ∀ x, base x → mass x ≠ 4) (lo : ∀ x, extra x → mass x = 4) :
    ∀ x, base x → ¬ extra x :=
  fun x p q => hi x p (lo x q)

end Early
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Early.transfer
#print axioms Spectrum.History.Counter.Early.mixedForbidden
#print axioms Spectrum.History.Counter.Early.singleOwner
#print axioms Spectrum.History.Counter.Early.targetOwner
#print axioms Spectrum.History.Counter.Early.reserved
