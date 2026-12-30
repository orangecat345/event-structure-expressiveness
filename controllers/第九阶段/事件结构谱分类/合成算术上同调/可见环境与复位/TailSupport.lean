import Std
namespace Spectrum.History.Counter
namespace Visible

variable {S A C I : Type}

/-- Physical steps interspersed with invisible-to-the-first-factor context steps.
    A code includes its context state. -/
inductive Walk (t : A → S → S → Prop) (f : A → C → C) (e : C → C → Prop)
    (s : S) (c : C) : S → C → Prop
  | init : Walk t f e s c s c
  | act {x y k a} : Walk t f e s c x k → t a x y → Walk t f e s c y (f a k)
  | time {x k l} : Walk t f e s c x k → e k l → Walk t f e s c x l

def Complete (H : I → S → Prop) (R : C → S → Prop) (c : C) :=
  ∃ i, ∀ x, H i x ↔ R c x

def Im (t : A → S → S → Prop) (a : A) (D : S → Prop) : S → Prop :=
  fun y => ∃ x, D x ∧ t a x y

/-- Read from a full source, then through zero or more proper sources.
    Each charged entry records the actual code before the next physical step,
    and the full forced image on that code. Entries are in reverse order. -/
inductive Suffix (t : A → S → S → Prop) (H : I → S → Prop) (R : C → S → Prop) :
    S → (S → Prop) → List (C × (S → Prop)) → Prop
  | start {a x y i} : H i x → t a x y → Suffix t H R y (Im t a (H i)) []
  | next {a x y c D L} : Suffix t H R x D L → (∀ u, D u → R c u) →
      (¬ Complete H R c) → t a x y → Suffix t H R y (Im t a D) ((c,D)::L)

variable {t : A → S → S → Prop} {f : A → C → C} {e : C → C → Prop}
    {H : I → S → Prop} {R : C → S → Prop} {x y s : S} {c k l : C}
    {D : S → Prop} {L : List (C × (S → Prop))}

theorem onArm (h : Suffix t H R x D L) : D x := by
  induction h with
  | start u v => exact ⟨_,u,v⟩
  | next _ _ _ v ih => exact ⟨_,ih,v⟩

theorem allCharged (h : Suffix t H R x D L) :
    ∀ p ∈ L, (¬ Complete H R p.1) ∧ (∀ y, p.2 y → R p.1 y) ∧ ∃ y, p.2 y := by
  induction h with
  | start => simp
  | next u v w _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h'
    · exact ⟨w,v,_,onArm u⟩
    · exact ih p h'

/-- A physical step must start at a full prescribed row or add one
    charged occurrence. External movement can only enlarge the image. -/
theorem tailExists (start : R c s) (base : Complete H R c)
    (forward : ∀ a b x y, R b x → t a x y → R (f a b) y)
    (expand : ∀ b d, e b d → ∀ x, R b x → R d x)
    (stay : ∀ b d, e b d → Complete H R b → Complete H R d)
    (path : Walk t f e s c x k) :
    R k x ∧ (Complete H R k ∨
      ∃ D L, Suffix t H R x D L ∧ (∀ u, D u → R k u)) := by
  induction path with
  | init => exact ⟨start,.inl base⟩
  | @time y b d _ g ih =>
    refine ⟨expand b d g _ ih.1,?_⟩
    rcases ih.2 with h|⟨D,L,h,q⟩
    · exact .inl (stay b d g h)
    · exact .inr ⟨D,L,h,fun x hx => expand b d g x (q x hx)⟩
  | @act y z b a _ g ih =>
    refine ⟨forward a b y z ih.1 g,Or.inr ?_⟩
    by_cases v : Complete H R b
    · obtain ⟨i,eq⟩ := v
      refine ⟨_,_,.start ((eq y).mpr ih.1) g,?_⟩
      rintro w ⟨u,r,h⟩
      exact forward a b u w ((eq _).mp r) h
    · obtain ⟨D,L,h,q⟩ := ih.2.resolve_left v
      refine ⟨_,_,.next h q v g,?_⟩
      rintro w ⟨u,r,h'⟩
      exact forward a b u w (q u r) h'

theorem billLast {a : A} {j : I}
    (start : R c s) (base : Complete H R c)
    (forward : ∀ a b x y, R b x → t a x y → R (f a b) y)
    (expand : ∀ b d, e b d → ∀ x, R b x → R d x)
    (stay : ∀ b d, e b d → Complete H R b → Complete H R d)
    (path : Walk t f e s c x k) (last : t a x y)
    (into : ∀ z, R (f a k) z → H j z)
    (hole : ∀ i, H i x → ¬ (∀ z, Im t a (H i) z → H j z)) :
    ∃ D L, Suffix t H R y (Im t a D) ((k,D)::L) ∧ (∀ z, Im t a D z → H j z) := by
  obtain ⟨reach,choice⟩ := tailExists start base forward expand stay path
  have ne : ¬ Complete H R k := by
    rintro ⟨i,z⟩
    apply hole i ((z x).mpr reach)
    rintro w ⟨u,p,q⟩
    exact into w (forward a k u w ((z u).mp p) q)
  obtain ⟨D,L,h,q⟩ := choice.resolve_left ne
  refine ⟨D,L,.next h q ne last,?_⟩
  rintro w ⟨u,p,r⟩
  exact into w (forward a k u w (q u p) r)

theorem sameFinalInput {h : C → I} {a : A} {r p : S → Prop} {i j : I}
    (forward : ∀ a b x y, R b x → t a x y → R (f a b) y)
    (includeRow : ∀ b x, R b x → H (h b) x)
    (owner₁ : h (f a c) = i) (owner₂ : h (f a c) = j)
    (carry₁ : ∀ z, r z → R c z) (carry₂ : ∀ z, p z → R c z) :
    i = j ∧ ∀ z, Im t a (fun u => r u ∨ p u) z → H j z := by
  refine ⟨owner₁.symm.trans owner₂,?_⟩
  rintro z ⟨u,q,v⟩
  rw [←owner₂]
  exact includeRow _ _ (forward a c u z (q.elim (carry₁ u) (carry₂ u)) v)

end Visible
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Visible.onArm
#print axioms Spectrum.History.Counter.Visible.allCharged
#print axioms Spectrum.History.Counter.Visible.tailExists
#print axioms Spectrum.History.Counter.Visible.billLast
#print axioms Spectrum.History.Counter.Visible.sameFinalInput
