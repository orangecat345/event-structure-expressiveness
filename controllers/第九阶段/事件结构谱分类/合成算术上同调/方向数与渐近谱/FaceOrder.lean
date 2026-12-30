import Std
namespace Spectrum.History.Counter
namespace FaceSpectrum

variable {V W U T : Type}

structure Faces (V : Type) where
  ok : (V → Prop) → Prop
  down : ∀ {r s}, ok s → (∀ v, r v → s v) → ok r
  small : ∀ s, (∀ v w, s v → s w → v = w) → ok s

def Pull (K : Faces V) (L : Faces W) (f : V → W) : Prop :=
  ∀ s, L.ok s → K.ok (fun v => s (f v))

def Img (f : V → W) (s : V → Prop) (w : W) : Prop := ∃ v, s v ∧ f v = w

def JoinFaces (K : Faces V) (L : Faces W) : Faces (V × W) where
  ok s := K.ok (Img Prod.fst s) ∧ L.ok (Img Prod.snd s)
  down := by
    rintro r s ⟨a,b⟩ h
    exact ⟨K.down a (by rintro i ⟨x,k,t⟩; exact ⟨x,h x k,t⟩),
           L.down b (by rintro i ⟨x,k,t⟩; exact ⟨x,h x k,t⟩)⟩
  small := by
    intro s h
    constructor
    · apply K.small
      rintro _ _ ⟨x,u,rfl⟩ ⟨y,v,rfl⟩
      exact congrArg Prod.fst (h x y u v)
    · apply L.small
      rintro _ _ ⟨x,u,rfl⟩ ⟨y,v,rfl⟩
      exact congrArg Prod.snd (h x y u v)

def Alt (K : Faces V) (L : Faces W) : Faces (Sum V W) where
  ok s := K.ok (fun i => s (.inl i)) ∧ L.ok (fun j => s (.inr j)) ∧
    ∀ i j, s (.inl i) → s (.inr j) → False
  down := by
    rintro r s ⟨a,b,q⟩ h
    exact ⟨K.down a (fun i => h (.inl i)), L.down b (fun j => h (.inr j)),
      fun i j x y => q i j (h _ x) (h _ y)⟩
  small := by
    intro s h
    exact ⟨K.small _ (fun _ _ x y => Sum.inl.inj (h _ _ x y)),
           L.small _ (fun _ _ x y => Sum.inr.inj (h _ _ x y)),
           fun _ _ x y => by have t := h _ _ x y; cases t⟩

variable {K : Faces V} {L : Faces W} {M : Faces U} {J : Faces T}
         {f : V → W} {g : U → T}

theorem pullId (K : Faces V) : Pull K K id := fun _ p => p

theorem pullTrans {l : W → U} (h : Pull K L f) (q : Pull L M l) :
    Pull K M (l ∘ f) := fun s t => h _ (q s t)

theorem obstruction : Pull K L f ↔ ∀ s, ¬K.ok s → ¬L.ok (Img f s) := by
  constructor
  · intro p s no yes
    exact no (K.down (p _ yes) (fun i x => ⟨i,x,rfl⟩))
  · intro p s yes
    apply Classical.byContradiction
    intro no
    exact p _ no (L.down yes (by rintro _ ⟨i,x,rfl⟩; exact x))

theorem pullProd (h : Pull K L f) (q : Pull M J g) :
    Pull (JoinFaces K M) (JoinFaces L J) (Prod.map f g) := by
  rintro s ⟨u,v⟩
  constructor
  · apply K.down (h _ u)
    rintro _ ⟨x,k,rfl⟩
    exact ⟨Prod.map f g x,k,rfl⟩
  · apply M.down (q _ v)
    rintro _ ⟨x,k,rfl⟩
    exact ⟨Prod.map f g x,k,rfl⟩

theorem pullSum (h : Pull K L f) (q : Pull M J g) :
    Pull (Alt K M) (Alt L J) (Sum.map f g) := by
  rintro s ⟨u,v,w⟩
  exact ⟨h _ u,q _ v, fun i j => w (f i) (g j)⟩

def Labels (T : Type) : Faces T where
  ok s := ∀ i j, s i → s j → i = j
  down := fun h q i j x y => h i j (q _ x) (q _ y)
  small := fun _ h => h

theorem scalarOrder (u : V → W) :
    Pull (Labels V) (Labels W) u ↔ Function.Injective u := by
  constructor
  · intro h i j a
    exact h (fun z => z = u j) (fun _ _ x y => x.trans y.symm) i j a rfl
  · intro h s a i j x y
    exact h (a _ _ x y)

theorem coloring (u : V → W) :
    Pull K (Labels W) u ↔ ∀ c, K.ok (fun i => u i = c) := by
  constructor
  · intro h c
    exact h (fun v => v = c) (fun _ _ x y => x.trans y.symm)
  · intro h s a
    by_cases e : ∃ v, s v
    · obtain ⟨v,q⟩ := e
      exact K.down (h v) (fun i t => a _ _ t q)
    · exact K.small _ (fun _ _ w _ => (e ⟨_,w⟩).elim)

theorem subrank (u : V → W) :
    Pull (Labels V) L u ↔
      ∀ i j, i ≠ j → ¬L.ok (fun z => z = u i ∨ z = u j) := by
  constructor
  · intro h i j a t
    exact a (h _ t i j (.inl rfl) (.inr rfl))
  · intro h s a i j x y
    apply Classical.byContradiction
    intro t
    exact h i j t (L.down a (by rintro _ (rfl | rfl) <;> assumption))

end FaceSpectrum
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.FaceSpectrum.pullId
#print axioms Spectrum.History.Counter.FaceSpectrum.pullTrans
#print axioms Spectrum.History.Counter.FaceSpectrum.obstruction
#print axioms Spectrum.History.Counter.FaceSpectrum.pullProd
#print axioms Spectrum.History.Counter.FaceSpectrum.pullSum
#print axioms Spectrum.History.Counter.FaceSpectrum.scalarOrder
#print axioms Spectrum.History.Counter.FaceSpectrum.coloring
#print axioms Spectrum.History.Counter.FaceSpectrum.subrank
