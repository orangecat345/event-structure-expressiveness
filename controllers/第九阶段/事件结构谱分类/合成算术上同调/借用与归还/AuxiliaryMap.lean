import FaceOrder
namespace Spectrum.History.Counter
namespace Catalytic
open FaceSpectrum

variable {X Y J : Type} {K : Faces X} {L : Faces Y} {f : X → Y}

def Apart (K : Faces X) (a b : X) := ¬K.ok (fun z => z = a ∨ z = b)
def Pairs (K : Faces X) := ∀ a b, ¬Apart K a b
def Separates (K : Faces X) := ∀ a b, a ≠ b →
    ∃ c, ¬K.ok (fun z => z = a ∨ z = b ∨ z = c)

def Replace (K : Faces X) (group : J → X) (i : J) (x : X) :=
  ∀ j, j ≠ i → Apart K x (group j)

theorem sendApart (h : Pull K L f) {a b : X} (p : Apart K a b) :
    Apart L (f a) (f b) := by
  intro q
  apply p
  apply K.down (h _ q)
  rintro x (rfl | rfl)
  · exact .inl rfl
  · exact .inr rfl

theorem replaceMono (h : Pull K L f) {g : J → X} {i : J} {x : X}
    (p : Replace K g i x) : Replace L (f ∘ g) i (f x) :=
  fun j t => sendApart h (p j t)

theorem noEqual (h : Pull K L f) (a : Separates K) (b : Pairs L) :
    Function.Injective f := by
  intro x y e
  apply Classical.byContradiction
  intro neq
  obtain ⟨z,t⟩ := a x y neq
  apply b (f x) (f z)
  intro u
  apply t
  apply K.down (h _ u)
  rintro v (rfl | rfl | rfl)
  · exact .inl rfl
  · exact .inl e.symm
  · exact .inr rfl

theorem pairsProd (a : Pairs K) (b : Pairs L) : Pairs (JoinFaces K L) := by
  intro x y no
  apply no
  constructor
  · have q := Classical.byContradiction (a x.1 y.1)
    apply K.down q
    rintro _ ⟨_,(rfl | rfl),rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · have q := Classical.byContradiction (b x.2 y.2)
    apply L.down q
    rintro _ ⟨_,(rfl | rfl),rfl⟩
    · exact .inl rfl
    · exact .inr rfl

theorem separatesProd (a : Separates K) (b : Separates L) :
    Separates (JoinFaces K L) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ neq
  by_cases e : s = u
  · have n : t ≠ v := by intro d; exact neq (by rw [d,e])
    obtain ⟨w,h⟩ := b t v n
    refine ⟨(s,w),?_⟩
    rintro ⟨_,q⟩
    apply h
    apply L.down q
    rintro z hz
    rcases hz with _|_|_ <;> subst z
    · exact ⟨(s,t),.inl rfl,rfl⟩
    · exact ⟨(u,v),.inr (.inl rfl),rfl⟩
    · exact ⟨(s,w),.inr (.inr rfl),rfl⟩
  · obtain ⟨w,h⟩ := a s u e
    refine ⟨(w,t),?_⟩
    rintro ⟨q,_⟩
    apply h
    apply K.down q
    rintro z hz
    rcases hz with _|_|_ <;> subst z
    · exact ⟨(s,t),.inl rfl,rfl⟩
    · exact ⟨(u,v),.inr (.inl rfl),rfl⟩
    · exact ⟨(w,t),.inr (.inr rfl),rfl⟩

theorem firstHarmless (a : Pairs K) {x y : X × Y} :
    Apart (JoinFaces K L) x y ↔ Apart L x.2 y.2 := by
  constructor
  · intro p q
    apply p
    constructor
    · apply K.down (Classical.byContradiction (a x.1 y.1))
      rintro _ ⟨_,(rfl | rfl),rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    · apply L.down q
      rintro _ ⟨_,(rfl | rfl),rfl⟩
      · exact .inl rfl
      · exact .inr rfl
  · rintro p ⟨_,q⟩
    apply p
    apply L.down q
    rintro _ (rfl | rfl)
    · exact ⟨x,.inl rfl,rfl⟩
    · exact ⟨y,.inr rfl,rfl⟩

theorem replaceProd (a : Pairs K) {g : J → X × Y} {i : J} {x : X × Y} :
    Replace (JoinFaces K L) g i x ↔ Replace L (Prod.snd ∘ g) i x.2 :=
  ⟨fun p j ne => (firstHarmless a).mp (p j ne),
   fun p j ne => (firstHarmless a).mpr (p j ne)⟩

/-- A tight two-way comparison A^2 --> A×J --> A^2. The inverse of the
    composite can be taken as a power of a finite permutation. -/
theorem cancelSmall (x : X) (g : Y → X) (u : X × X → X × Y) (v : X × X → X × X)
    (hu : Pull (JoinFaces K K) (JoinFaces K L) u) (hv : Pull (JoinFaces K K) (JoinFaces K K) v)
    (eq : ∀ z, Prod.map id g (u (v z)) = z)
    (inj : Function.Injective g) :
    ∃ r : X → Y, Pull K L r ∧ (∀ y, g (r y) = y) ∧ (∀ y, r (g y) = y) := by
  let r := fun y => (u (v (x,y))).2
  have a : ∀ y, g (r y) = y := fun y => congrArg Prod.snd (eq (x,y))
  have b : ∀ y, r (g y) = y := fun y => inj (a _)
  have c : ∀ y, (u (v (x,y))).1 = x := fun y => congrArg Prod.fst (eq (x,y))
  refine ⟨r,?_,a,b⟩
  intro s p
  let target := fun z : X × Y => z.1 = x ∧ s z.2
  have t : (JoinFaces K L).ok target := by
    constructor
    · apply K.small
      rintro _ _ ⟨_,q,rfl⟩ ⟨_,d,rfl⟩
      exact q.1.trans d.1.symm
    · apply L.down p
      rintro _ ⟨_,q,rfl⟩
      exact q.2
  apply K.down (hv _ (hu _ t)).2
  intro j m
  exact ⟨(x,j),⟨c j,m⟩,rfl⟩

end Catalytic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Catalytic.sendApart
#print axioms Spectrum.History.Counter.Catalytic.replaceMono
#print axioms Spectrum.History.Counter.Catalytic.noEqual
#print axioms Spectrum.History.Counter.Catalytic.pairsProd
#print axioms Spectrum.History.Counter.Catalytic.separatesProd
#print axioms Spectrum.History.Counter.Catalytic.firstHarmless
#print axioms Spectrum.History.Counter.Catalytic.replaceProd
#print axioms Spectrum.History.Counter.Catalytic.cancelSmall
