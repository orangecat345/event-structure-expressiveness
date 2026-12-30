import PureClosure
namespace Spectrum.History.Counter
namespace Odd

variable {S T A B V W : Type}

/-- Every forward-invariant predicate containing one point contains every point. -/
def Strong (t : A → S → S → Prop) : Prop :=
  ∀ P : S → Prop, (∀ a x y, P x → t a x y → P y) → ∀ x, P x → ∀ y, P y

def Interleave (t : A → S → S → Prop) (u : B → T → T → Prop) :
    A ⊕ B → S × T → S × T → Prop
  | .inl a, (x,y), (z,w) => t a x z ∧ y = w
  | .inr b, (x,y), (z,w) => u b y w ∧ x = z

def Box (H : V → S → Prop) (G : W → T → Prop) (p : V × W) (z : S × T) :=
  H p.1 z.1 ∧ G p.2 z.2

def ToLeft (U : V × W → Prop) (i : V) := ∃ j, U (i,j)
def ToRight (U : V × W → Prop) (j : W) := ∃ i, U (i,j)

variable {t : A → S → S → Prop} {u : B → T → T → Prop}
    {H : V → S → Prop} {G : W → T → Prop} {U : V × W → Prop}
    {r : S × T → S × T → Prop}

theorem carryLeft (h : Stable (Interleave t u) r) (k : Strong u)
    {x x' : S} {y : T} (e : r (x,y) (x',y)) :
    ∀ z, r (x,z) (x',z) := by
  refine k (fun v => r (x,v) (x',v)) ?_ y e
  intro b a c g f
  exact h.step (a := .inr b) g ⟨f,rfl⟩ ⟨f,rfl⟩

theorem carryRight (h : Stable (Interleave t u) r) (k : Strong t)
    {y y' : T} {x : S} (e : r (x,y) (x,y')) :
    ∀ z, r (z,y) (z,y') := by
  refine k (fun v => r (v,y) (v,y')) ?_ x e
  intro b a c g f
  exact h.step (a := .inl b) g ⟨f,rfl⟩ ⟨f,rfl⟩

theorem restrictLeft (y : T) (k : Strong u) (g : ∀ j, ∃ z, G j z)
    (p : Can (Interleave t u) (Box H G) U) : Can t H (ToLeft U) := by
  obtain ⟨s,h,b,f⟩ := p
  refine ⟨fun x z => s (x,y) (z,y),?_,?_,?_⟩
  · exact ⟨fun _ => h.refl _,fun v => h.symm v,fun a c => h.trans a c,
       fun {a _ _ _ _} v l w => h.step (a := .inl a) v ⟨l,rfl⟩ ⟨w,rfl⟩⟩
  · intro x
    obtain ⟨i,w⟩ := b (x,y)
    exact ⟨i.1,fun z a => (w (z,y) a).1⟩
  · rintro i ⟨j,w⟩ x z e l
    obtain ⟨d,hd⟩ := g j
    exact carryLeft h k (f (i,j) w (x,d) (z,d) ⟨e,hd⟩ ⟨l,hd⟩) y

theorem restrictRight (x : S) (k : Strong t) (g : ∀ i, ∃ z, H i z)
    (p : Can (Interleave t u) (Box H G) U) : Can u G (ToRight U) := by
  obtain ⟨s,h,b,f⟩ := p
  refine ⟨fun y z => s (x,y) (x,z),?_,?_,?_⟩
  · exact ⟨fun _ => h.refl _,fun v => h.symm v,fun a c => h.trans a c,
       fun {a _ _ _ _} v l w => h.step (a := .inr a) v ⟨l,rfl⟩ ⟨w,rfl⟩⟩
  · intro y
    obtain ⟨j,w⟩ := b (x,y)
    exact ⟨j.2,fun z a => (w (x,z) a).2⟩
  · rintro j ⟨i,w⟩ y z e l
    obtain ⟨d,hd⟩ := g i
    exact carryRight h k (f (i,j) w (d,y) (d,z) ⟨hd,e⟩ ⟨hd,l⟩) x

theorem rectangularLift (L : Can t H (ToLeft U)) (R : Can u G (ToRight U)) :
    Can (Interleave t u) (Box H G) U := by
  obtain ⟨s,h,b,f⟩ := L
  obtain ⟨s',h',b',f'⟩ := R
  refine ⟨fun z w => s z.1 w.1 ∧ s' z.2 w.2,?_,?_,?_⟩
  · refine ⟨fun _ => ⟨h.refl _,h'.refl _⟩,
        fun m => ⟨h.symm m.1,h'.symm m.2⟩,
        fun m n => ⟨h.trans m.1 n.1,h'.trans m.2 n.2⟩,?_⟩
    rintro (a|a) ⟨x,y⟩ ⟨z,w⟩ ⟨x',y'⟩ ⟨z',w'⟩ ⟨e,l⟩ b₁ b₂
    · obtain ⟨p,rfl⟩ := b₁
      obtain ⟨q,rfl⟩ := b₂
      exact ⟨h.step e p q,l⟩
    · obtain ⟨p,rfl⟩ := b₁
      obtain ⟨q,rfl⟩ := b₂
      exact ⟨e,h'.step l p q⟩
  · intro v
    obtain ⟨i,a⟩ := b v.1
    obtain ⟨j,c⟩ := b' v.2
    exact ⟨(i,j),fun w e => ⟨a w.1 e.1,c w.2 e.2⟩⟩
  · intro ij m v w p q
    exact ⟨f ij.1 ⟨ij.2,m⟩ v.1 w.1 p.1 q.1,f' ij.2 ⟨ij.1,m⟩ v.2 w.2 p.2 q.2⟩

theorem rectangularTest (x : S) (y : T) (k : Strong t) (l : Strong u)
    (a : ∀ i, ∃ z, H i z) (b : ∀ j, ∃ z, G j z) :
    Can (Interleave t u) (Box H G) U ↔ Can t H (ToLeft U) ∧ Can u G (ToRight U) :=
  ⟨fun p => ⟨restrictLeft y l b p,restrictRight x k a p⟩,fun p => rectangularLift p.1 p.2⟩

end Odd
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Odd.carryLeft
#print axioms Spectrum.History.Counter.Odd.carryRight
#print axioms Spectrum.History.Counter.Odd.restrictLeft
#print axioms Spectrum.History.Counter.Odd.restrictRight
#print axioms Spectrum.History.Counter.Odd.rectangularLift
#print axioms Spectrum.History.Counter.Odd.rectangularTest
