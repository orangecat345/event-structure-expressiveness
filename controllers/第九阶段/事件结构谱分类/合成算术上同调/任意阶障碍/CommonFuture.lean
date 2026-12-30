import DirectionProduct
namespace Spectrum.History.Counter
namespace Universal
open Odd

variable {S T A B V W : Type}

def Forward (t : A → S → S → Prop) (x y : S) :=
  ∀ P : S → Prop, (∀ a v w, P v → t a v w → P w) → P x → P y

/-- For every relevant label it suffices that some member of the block
    can reach the chosen common cut. Strong connectivity is not needed. -/
def MeetAt (t : A → S → S → Prop) (H : V → S → Prop)
    (core : V → Prop) (y : S) :=
  ∀ i, core i → ∃ x, H i x ∧ Forward t x y

variable {t : A → S → S → Prop} {u : B → T → T → Prop}
    {H : V → S → Prop} {G : W → T → Prop} {U : V × W → Prop}
    {core : V → Prop} {aux : W → Prop} {x : S} {y : T}

theorem pairPath {x' : S} {y' : T}
    (h : Forward t x x') (k : Forward u y y') :
    Forward (Interleave t u) (x,y) (x',y') := by
  intro P step first
  have l := h (fun v => P (v,y))
    (fun a _ _ e f => step (.inl a) _ _ e ⟨f,rfl⟩) first
  exact k (fun v => P (x',v))
    (fun b _ _ e f => step (.inr b) _ _ e ⟨f,rfl⟩) l

theorem pairMeet (h : MeetAt t H core x) (k : MeetAt u G aux y) :
    MeetAt (Interleave t u) (Box H G) (fun p => core p.1 ∧ aux p.2) (x,y) := by
  rintro ⟨i,j⟩ ⟨a,b⟩
  obtain ⟨v,p,k₁⟩ := h i a
  obtain ⟨w,q,k₂⟩ := k j b
  exact ⟨(v,w),⟨p,q⟩,pairPath k₁ k₂⟩

theorem firstFace (h : MeetAt u G aux y)
    (only : ∀ i j, U (i,j) → aux j)
    (p : Can (Interleave t u) (Box H G) U) : Can t H (ToLeft U) := by
  obtain ⟨s,g,b,f⟩ := p
  refine ⟨fun x z => s (x,y) (z,y),?_,?_,?_⟩
  · exact ⟨fun _ => g.refl _,fun v => g.symm v,fun a c => g.trans a c,
       fun {a _ _ _ _} v l w => g.step (a := .inl a) v ⟨l,rfl⟩ ⟨w,rfl⟩⟩
  · intro v
    obtain ⟨i,w⟩ := b (v,y)
    exact ⟨i.1,fun z a => (w (z,y) a).1⟩
  · rintro i ⟨j,w⟩ v z e l
    obtain ⟨d,hd,path⟩ := h j (only i j w)
    exact path (fun q => s (v,q) (z,q))
      (fun a _ _ q r => g.step (a := .inr a) q ⟨r,rfl⟩ ⟨r,rfl⟩)
      (f (i,j) w (v,d) (z,d) ⟨e,hd⟩ ⟨l,hd⟩)

theorem secondFace (h : MeetAt t H core x)
    (only : ∀ i j, U (i,j) → core i)
    (p : Can (Interleave t u) (Box H G) U) : Can u G (ToRight U) := by
  obtain ⟨s,g,b,f⟩ := p
  refine ⟨fun y z => s (x,y) (x,z),?_,?_,?_⟩
  · exact ⟨fun _ => g.refl _,fun v => g.symm v,fun a c => g.trans a c,
       fun {a _ _ _ _} v l w => g.step (a := .inr a) v ⟨l,rfl⟩ ⟨w,rfl⟩⟩
  · intro v
    obtain ⟨j,w⟩ := b (x,v)
    exact ⟨j.2,fun z a => (w (x,z) a).2⟩
  · rintro j ⟨i,w⟩ v z e l
    obtain ⟨d,hd,path⟩ := h i (only i j w)
    exact path (fun q => s (q,v) (q,z))
      (fun a _ _ q r => g.step (a := .inl a) q ⟨r,rfl⟩ ⟨r,rfl⟩)
      (f (i,j) w (d,v) (d,z) ⟨hd,e⟩ ⟨hd,l⟩)

theorem meetIff (h : MeetAt t H core x) (k : MeetAt u G aux y)
    (only : ∀ i j, U (i,j) → core i ∧ aux j) :
    Can (Interleave t u) (Box H G) U ↔ Can t H (ToLeft U) ∧ Can u G (ToRight U) :=
  ⟨fun p => ⟨firstFace k (fun i j z => (only i j z).2) p,
              secondFace h (fun i j z => (only i j z).1) p⟩,
    fun p => rectangularLift p.1 p.2⟩

end Universal
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Universal.pairPath
#print axioms Spectrum.History.Counter.Universal.pairMeet
#print axioms Spectrum.History.Counter.Universal.firstFace
#print axioms Spectrum.History.Counter.Universal.secondFace
#print axioms Spectrum.History.Counter.Universal.meetIff
