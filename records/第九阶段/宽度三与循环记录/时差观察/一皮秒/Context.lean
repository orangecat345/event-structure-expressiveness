import Std

/-! Cost of revealing a context to the encoder. A conflict is directed
    for generality. For an undirected graph both orientations are used.
    This file deals with the abstract message graph, not Verilog traces. -/

namespace ContextCode
variable {A B C : Type}

abbrev Rel (As : Type) := As → As → Prop
def Hom (G : Rel A) (H : Rel B) (f : A → B) :=
  ∀ a b, G a b → H (f a) (f b)
def Same (G : Rel A) (H : Rel B) :=
  (∃ f, Hom G H f) ∧ (∃ g, Hom H G g)

def Good (G : Rel A) (f : A → C) :=
  ∀ a b, G a b → f a ≠ f b

theorem pullback {G : Rel A} {H : Rel B} {f : A → B}
    (hf : Hom G H f) {e : B → C} (he : Good H e) : Good G (e ∘ f) :=
  fun a b h => he _ _ (hf a b h)

theorem sameMessages {G : Rel A} {H : Rel B} (h : Same G H) (M : Type) :
    (∃ f : A → M, Good G f) ↔ (∃ g : B → M, Good H g) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact ⟨fun ⟨f,hf⟩ => ⟨_,pullback hq hf⟩, fun ⟨g,hg⟩ => ⟨_,pullback hp hg⟩⟩

/-- The new vertex (none) has just one old neighbour. -/
def Leaf (G : Rel A) (root : A) : Rel (Option A)
  | some x, some y => G x y
  | some x, none   => x = root
  | none, some y   => y = root
  | none, none     => False

def retag (v : A) : Option A → A
  | some x => x
  | none => v

theorem embed (G : Rel A) (root : A) : Hom G (Leaf G root) some :=
  fun _ _ h => h

theorem collapse {G : Rel A} {u v : A} (p : G u v) (q : G v u) :
    Hom (Leaf G u) G (retag v) := by
  intro a b h
  cases a <;> cases b <;> simp [Leaf, retag] at *
  · exact h.symm ▸ q
  · exact h.symm ▸ p
  · exact h

theorem addLeaf {G : Rel A} {u v : A} (p : G u v) (q : G v u) :
    Same (Leaf G u) G := ⟨⟨_,collapse p q⟩,⟨_,embed _ _⟩⟩

theorem cannotForget {G : Rel A} {u : A} {f : Option A → C}
    (h : Good (Leaf G u) f) : f none ≠ f (some u) :=
  h _ _ rfl

theorem impossible (G : Rel A) (u : A) (e : A → C) :
    ¬ Good (Leaf G u) (e ∘ retag u) :=
  fun he => cannotForget he rfl

/-- If the new letter conflicts with every member of a clique,
    then one really does have to add a new message for this clique. -/
theorem forcedExtra {G : Rel (Option A)} {f : Option A → C}
    (h : Good G f) (all : ∀ x, G none (some x)) :
    ∀ x, f none ≠ f (some x) := fun x => h _ _ (all x)

/-- A single added vertex can be folded back by fixing the old letters
    exactly when one old letter contains all its in/out neighbours. -/
theorem canFold {G : Rel A} {H : Rel (Option A)} {u : A}
    (inside : ∀ a b, H (some a) (some b) → G a b)
    (noLoop : ¬ H none none) :
    Hom H G (retag u) ↔
      (∀ b, H none (some b) → G u b) ∧ (∀ a, H (some a) none → G a u) := by
  constructor
  · intro f
    exact ⟨fun b => f none (some b), fun a => f (some a) none⟩
  · rintro ⟨inward,outward⟩ a b h
    cases a <;> cases b
    · exact False.elim (noLoop h)
    · exact inward _ h
    · exact outward _ h
    · exact inside _ _ h

variable {I : Type}
def anyPower (I : Type) (G : Rel A) : Rel (I → A) :=
  fun x y => ∃ i, G (x i) (y i)
def jointPower (I : Type) (G : Rel A) : Rel (I → A) :=
  fun x y => (∃ i, G (x i) (y i)) ∧ (∀ j, x j = y j ∨ G (x j) (y j))

theorem mapAny {G : Rel A} {H : Rel B} {f : A → B} (p : Hom G H f) :
    Hom (anyPower I G) (anyPower I H) (fun x => f ∘ x) :=
  fun _ _ ⟨i,hi⟩ => ⟨i,p _ _ hi⟩

theorem mapJoint {G : Rel A} {H : Rel B} {f : A → B} (p : Hom G H f) :
    Hom (jointPower I G) (jointPower I H) (fun x => f ∘ x) := by
  rintro x y ⟨⟨i,hi⟩,all⟩
  refine ⟨⟨i,p _ _ hi⟩,?_⟩
  intro j
  exact (all j).imp (congrArg f) (p _ _)

theorem samePowers {G : Rel A} {H : Rel B} (I : Type) (h : Same G H) :
    Same (anyPower I G) (anyPower I H) ∧ Same (jointPower I G) (jointPower I H) := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact ⟨⟨⟨_,mapAny hp⟩,⟨_,mapAny hq⟩⟩,⟨⟨_,mapJoint hp⟩,⟨_,mapJoint hq⟩⟩⟩

theorem invariant {G : Rel A} {H : Rel B}
    {D : Type} (le : D → D → Prop) (anti : ∀ x y, le x y → le y x → x = y)
    (F : (V : Type) → Rel V → D)
    (mon : ∀ (U V : Type) (g : Rel U) (h : Rel V) (f : U → V), Hom g h f → le (F U g) (F V h))
    (h : Same G H) : F A G = F B H := by
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
  exact anti _ _ (mon _ _ _ _ _ hp) (mon _ _ _ _ _ hq)

#print axioms sameMessages
#print axioms collapse
#print axioms addLeaf
#print axioms cannotForget
#print axioms impossible
#print axioms forcedExtra
#print axioms canFold
#print axioms samePowers
#print axioms invariant

end ContextCode
