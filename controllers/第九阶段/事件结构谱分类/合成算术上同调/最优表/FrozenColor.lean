import Std
namespace Spectrum.History.Counter

variable {X Y Q : Type}

/-- One code is reached at x and x' with identical remaining cut. -/
def Bond (R : X → Y → Q → Prop) (x x' : X) : Prop :=
  ∃ y q, R x y q ∧ R x' y q

def WidthTwo (R : X → Y → Q → Prop) : Prop :=
  ∀ x y q r s, R x y q → R x y r → R x y s → q = r ∨ q = s ∨ r = s

def Acts (R : X → Y → Q → Prop) : Prop :=
  ∀ y z, ∃ f : Q → Q, ∀ x q, R x y q → R x z (f q)

theorem everywhere {R : X → Y → Q → Prop} (acts : Acts R)
    {x x'} (b : Bond R x x') (y) : ∃ q, R x y q ∧ R x' y q := by
  obtain ⟨t,q,h,k⟩ := b
  obtain ⟨f,a⟩ := acts t y
  exact ⟨f q,a x q h,a x' q k⟩

/-- Split witness with two globally distinguishable partners.
    Two sheets are total, disjoint, and each is transported independently. -/
theorem sheets {R : X → Y → Q → Prop} (acts : Acts R)
    (width : WidthTwo R) {x p n} (a : Bond R x p) (b : Bond R x n)
    (apart : ∀ i j q, R p i q → R n j q → False) :
    ∃ h k : Y → Q,
      (∀ y, R p y (h y) ∧ R n y (k y)) ∧
      (∀ i j, h i ≠ k j) ∧
      (∀ y q, R x y q ↔ q = h y ∨ q = k y) ∧
      (∀ i j (f : Q → Q), (∀ t q, R t i q → R t j (f q)) →
        f (h i) = h j ∧ f (k i) = k j) := by
  let h := fun y => Classical.choose (everywhere acts a y)
  let k := fun y => Classical.choose (everywhere acts b y)
  have H : ∀ i, R x i (h i) ∧ R p i (h i) :=
    fun i => Classical.choose_spec (everywhere acts a i)
  have K : ∀ i, R x i (k i) ∧ R n i (k i) :=
    fun i => Classical.choose_spec (everywhere acts b i)
  have dis : ∀ i j, h i ≠ k j := by
    intro i j he
    exact apart i j (k j) (he ▸ (H i).2) (K j).2
  have allCodes : ∀ y q, R x y q ↔ q = h y ∨ q = k y := by
    intro y q
    constructor
    · intro hq
      rcases width x y q (h y) (k y) hq (H y).1 (K y).1 with hx|hk|bad
      · exact .inl hx
      · exact .inr hk
      · exact False.elim (dis _ _ bad)
    · rintro (rfl|rfl)
      · exact (H y).1
      · exact (K y).1
  refine ⟨h,k,fun i => ⟨(H i).2,(K i).2⟩,dis,allCodes,?_⟩
  intro i j f z
  constructor
  · rcases (allCodes j _).mp (z _ _ (H i).1) with good|bad
    · exact good
    · exact False.elim (apart j j (k j) (bad ▸ z _ _ (H i).2) (K j).2)
  · rcases (allCodes j _).mp (z _ _ (K i).1) with bad|good
    · exact False.elim (apart j j (h j) (H j).2 (bad ▸ z _ _ (K i).2))
    · exact good

/-- The whole other bond graph is a union of the two kernels. -/
theorem two_kernels {R : X → Y → Q → Prop} (acts : Acts (fun y x => R x y))
    (x : X) (h k : Y → Q) (dis : ∀ i j, h i ≠ k j)
    (covers : ∀ y q, R x y q ↔ q = h y ∨ q = k y) (i j : Y) :
    Bond (fun y x => R x y) i j ↔ h i = h j ∨ k i = k j := by
  constructor
  · intro b
    obtain ⟨q,hi,hj⟩ := everywhere acts b x
    rcases (covers i q).mp hi with a|a <;> rcases (covers j q).mp hj with c|c
    · exact .inl (a.symm.trans c)
    · exact False.elim (dis _ _ (a.symm.trans c))
    · exact False.elim (dis _ _ (c.symm.trans a))
    · exact .inr (a.symm.trans c)
  · rintro (e|e)
    · exact ⟨x,h i,(covers i _).mpr (.inl rfl),(covers j _).mpr (.inl e)⟩
    · exact ⟨x,k i,(covers i _).mpr (.inr rfl),(covers j _).mpr (.inr e)⟩

/-- A horizontal, vertical, and opposite horizontal bond cost three
    different codes if no code through the first corner has both projections. -/
theorem three_corners (R : Bool → Bool → Q → Prop)
    (no : ∀ s x y, R false false s → R true y s → R x true s → False)
    {a b c} (A : R false false a) (A' : R true false a)
    (B : R false false b) (B' : R false true b)
    (C : R false true c) (C' : R true true c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_,?_,?_⟩
  · intro e; subst b; exact no _ _ _ A A' B'
  · intro e; subst c; exact no _ _ _ A A' C
  · intro e; subst c; exact no _ _ _ B C' B'

theorem triple_price :
    2516*52 ≤ 2^17 ∧ 2^17 < (132200:Nat) ∧
    50^3+40*3*60 = (132200:Nat) ∧ 2*50^3-49^3 = (132351:Nat) := by decide
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.everywhere
#print axioms Spectrum.History.Counter.sheets
#print axioms Spectrum.History.Counter.two_kernels
#print axioms Spectrum.History.Counter.three_corners
#print axioms Spectrum.History.Counter.triple_price
