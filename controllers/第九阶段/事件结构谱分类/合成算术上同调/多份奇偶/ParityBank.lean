import Std
namespace Spectrum.History.Counter
namespace Spokes
variable {I : Type} {A : I → Type} {C : Type}
abbrev Word (A : I → Type) := ∀ i, A i
variable (o ℓ : Word A)

def outside (x : Word A) := ∀ i, x i ≠ o i
def single (x : Word A) (i : I) := x i = o i ∧ ∀ k, k ≠ i → x k ≠ o k

noncomputable def fill (x : Word A) : Word A := by
  classical
  exact fun i => if x i = o i then ℓ i else x i

theorem sameOutside {f : Word A → C}
    (sep : ∀ x y, f x = f y → ∀ i, x i ≠ o i → y i ≠ o i → x i = y i)
    {x y : Word A} (hx : outside o x) (hy : outside o y) (h : f x = f y) :
    x = y := funext fun i => sep x y h i (hx i) (hy i)

theorem noCrossing {f : Word A → C}
    (sep : ∀ x y, f x = f y → ∀ i, x i ≠ o i → y i ≠ o i → x i = y i)
    (line : ∀ x y, f x = f y → ∀ i, (∀ k, k ≠ i → x k = y k) → x i = y i)
    {x y : Word A} {i : I} (hx : outside o x) (hy : single o y i) :
    f x ≠ f y := by
  intro h
  have e := line x y h i (fun k hki => sep x y h k (hx k) (hy.2 k hki))
  exact hx i (e.trans hy.1)

def RestRule (f : Word A → C) :=
  ∀ (x y : Word A) i j, single o x i → single o y j →
    i ≠ j → f x = f y → y i = ℓ i ∧ x j = ℓ j

theorem fillUnique {f : Word A → C}
    (sep : ∀ x y, f x = f y → ∀ i, x i ≠ o i → y i ≠ o i → x i = y i)
    (rule : RestRule o ℓ f)
    {x y : Word A} {i j : I} (hx : single o x i) (hy : single o y j) (h : f x = f y) :
    fill o ℓ x = fill o ℓ y := by
  classical
  funext k
  by_cases e : k = i
  · subst k
    by_cases d : i = j
    · subst j
      simp [fill, hx.1, hy.1]
    · simp [fill, hx.1, (rule x y i j hx hy d h).1]
  · by_cases d : k = j
    · subst k
      have w := (rule x y i j hx hy (Ne.symm e) h).2
      simp [fill, hy.1, w]
    · have w := sep x y h k (hx.2 k e) (hy.2 k d)
      simp [fill, w]

def Boundary := {x : Word A // outside o x}
def Hit := {x : Word A // outside o x ∧ ∃ i, x i = ℓ i}

theorem oneHole (x : Hit o ℓ) :
    ∃ y : Word A, (∃ i, single o y i) ∧ fill o ℓ y = x.val := by
  classical
  obtain ⟨i,hi⟩ := x.property.2
  let y : Word A := fun j => if j = i then o j else x.val j
  refine ⟨y, ⟨i, ?_, ?_⟩, ?_⟩
  · simp [y]
  · intro j hj
    simp [y,hj,x.property.1 j]
  · funext j
    by_cases h : j = i
    · subst j
      simp [fill,y,hi]
    · simp [fill,y,h,x.property.1 j]

/-- The first bank is the product of all noncentral sets. The second is its
    subset meeting at least one distinguished leaf, with one hole removed.
    The two injections use disjoint codes. -/
theorem lowerEmbedding (f : Word A → C)
    (sep : ∀ x y, f x = f y → ∀ i, x i ≠ o i → y i ≠ o i → x i = y i)
    (line : ∀ x y, f x = f y → ∀ i, (∀ k, k ≠ i → x k = y k) → x i = y i)
    (rule : RestRule o ℓ f) :
    ∃ g : Boundary o ⊕ Hit o ℓ → C,
      (∀ a, ∃ x, f x = g a) ∧ ∀ a b, g a = g b → a = b := by
  classical
  let pick := fun x : Hit o ℓ => Classical.choose (oneHole o ℓ x)
  have spec (x : Hit o ℓ) : (∃ i, single o (pick x) i) ∧ fill o ℓ (pick x) = x.val :=
    Classical.choose_spec (oneHole o ℓ x)
  let g : Boundary o ⊕ Hit o ℓ → C := Sum.elim (fun x => f x.val) (fun x => f (pick x))
  refine ⟨g, ?_, ?_⟩
  · intro a
    cases a with
    | inl x => exact ⟨x.val,rfl⟩
    | inr y => exact ⟨pick y,rfl⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext (sameOutside o sep x.property y.property h))
    · obtain ⟨_,hy⟩ := (spec y).1
      exact (noCrossing o sep line x.property hy h).elim
    · obtain ⟨_,hx⟩ := (spec x).1
      exact (noCrossing o sep line y.property hx h.symm).elim
    · obtain ⟨_,hx⟩ := (spec x).1
      obtain ⟨_,hy⟩ := (spec y).1
      have e := fillUnique o ℓ sep rule hx hy h
      exact congrArg Sum.inr (Subtype.ext (((spec x).2.symm.trans e).trans (spec y).2))

end Spokes
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Spokes.sameOutside
#print axioms Spectrum.History.Counter.Spokes.noCrossing
#print axioms Spectrum.History.Counter.Spokes.fillUnique
#print axioms Spectrum.History.Counter.Spokes.oneHole
#print axioms Spectrum.History.Counter.Spokes.lowerEmbedding
