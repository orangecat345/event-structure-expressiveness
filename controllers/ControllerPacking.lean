import ControllerDiamond

/-!
One-step experiments separating representatives, for arbitrary (including
jointly encoded) deterministic controllers on the same observed plant.
-/
namespace ControllerAudit.Product

variable {C S A O I T B U E P J : Type}
variable {D : Device C S A O} {H : Device C T A O} {F : Device B U E P}

structure SamePlant (D : Device C S A O) (H : Device C T A O) : Prop where
  initial : D.resetCut = H.resetCut
  edge : ∀ c a d, D.legal c a d ↔ H.legal c a d
  observe : ∀ c, D.expected c = H.expected c

def Test (D : Device C S A O) (c d : C) : Prop :=
  D.expected c ≠ D.expected d ∨
    ∃ a x y, D.legal c a x ∧ D.legal d a y ∧ D.expected x ≠ D.expected y

def Packing (D : Device C S A O) (I : Type) : Prop :=
  ∃ selectCut : I → C, (∀ i, ∃ s, Reach D (selectCut i) s) ∧
    ∀ i j, i ≠ j → Test D (selectCut i) (selectCut j)

theorem same_reach (h : SamePlant D H) (ok : Correct H)
    {c : C} {s : S} (p : Reach D c s) : ∃ t, Reach H c t := by
  induction p with
  | start => rw [h.initial]; exact ⟨_,.start⟩
  | fire _ edge _ ih =>
    obtain ⟨t,ht⟩ := ih
    have e := (h.edge _ _ _).mp edge
    obtain ⟨u,hu⟩ := (ok _ _ ht).2 _ _ e
    exact ⟨u,.fire ht e hu⟩

theorem test_distinct (h : SamePlant D H) (ok : Correct H)
    {c d : C} {s t : T} (p : Reach H c s) (q : Reach H d t) (test : Test D c d) :
    s ≠ t := by
  rintro rfl
  have same {x y : C} {u : T} (hx : Reach H x u) (hy : Reach H y u) :
      D.expected x = D.expected y :=
    (h.observe x).trans (((ok _ _ hx).1.symm.trans (ok _ _ hy).1).trans (h.observe y).symm)
  rcases test with diff | ⟨a,x,y,e,f,diff⟩
  · exact diff (same p q)
  · have m := (h.edge _ _ _).mp e
    have n := (h.edge _ _ _).mp f
    obtain ⟨u,r⟩ := (ok _ _ p).2 _ _ m
    exact diff (same (.fire p m r) (.fire q n r))

theorem same_plant_product {W : Type} {G : Device B W E P}
    (h : SamePlant D H) (g : SamePlant F G) :
    SamePlant (independent D F) (independent H G) where
  initial := Prod.ext h.initial g.initial
  edge := by
    rintro ⟨c,b⟩ evt ⟨d,k⟩
    cases evt with
    | inl a => exact and_congr (h.edge c a d) Iff.rfl
    | inr e => exact and_congr (g.edge b e k) Iff.rfl
  observe _ := Prod.ext (h.observe _) (g.observe _)

theorem same_plant_repeat (h : SamePlant D H) (n : Nat) :
    SamePlant (repeatDevice D n) (repeatDevice H n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ _ _ => Iff.rfl,fun _ => rfl⟩
  | succ n ih => exact same_plant_product h ih

/-- An injection into actually reachable codes of any correct implementation.
The candidate may have an unrelated code type and an arbitrary update rule. -/
theorem packing_lower (p : Packing D I) (h : SamePlant D H) (ok : Correct H) :
    ∃ f : I → T, (∀ i, ∃ c, Reach H c (f i)) ∧ ∀ i j, f i = f j → i = j := by
  obtain ⟨c,run,sep⟩ := p
  have hit (i : I) : ∃ t, Reach H (c i) t := by
    obtain ⟨_,e⟩ := run i
    exact same_reach h ok e
  let f (i : I) := Classical.choose (hit i)
  have hf (i : I) : Reach H (c i) (f i) := Classical.choose_spec (hit i)
  refine ⟨f,fun i => ⟨c i,hf i⟩,?_⟩
  intro i j eq
  apply Classical.byContradiction
  intro neq
  exact test_distinct h ok (hf i) (hf j) (sep i j neq) eq

theorem packing_product (d : Packing D I) (f : Packing F J) :
    Packing (independent D F) (I × J) := by
  obtain ⟨p,dp,sp⟩ := d
  obtain ⟨q,dq,sq⟩ := f
  refine ⟨fun v => (p v.1,q v.2),?_,?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨_,x⟩ := dp i
    obtain ⟨_,y⟩ := dq j
    exact ⟨_,interleave D F x y⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ neq
    by_cases same : i=k
    · have other : j ≠ l := fun w => neq (Prod.ext same w)
      rcases sq j l other with miss | ⟨a,x,y,e,g,miss⟩
      · exact Or.inl fun z => miss (congrArg Prod.snd z)
      · exact Or.inr ⟨.inr a,(p i,x),(p k,y),⟨e,rfl⟩,⟨g,rfl⟩,
          fun z => miss (congrArg Prod.snd z)⟩
    · rcases sp i k same with miss | ⟨a,x,y,e,g,miss⟩
      · exact Or.inl fun z => miss (congrArg Prod.fst z)
      · exact Or.inr ⟨.inl a,(x,q j),(y,q l),⟨e,rfl⟩,⟨g,rfl⟩,
          fun z => miss (congrArg Prod.fst z)⟩

theorem packing_repeat (p : Packing D I) (n : Nat) :
    Packing (repeatDevice D n) (Word I n) := by
  induction n with
  | zero => exact ⟨fun _ => (),fun _ => ⟨(),.start⟩,
      fun i j h => False.elim (h (@Subsingleton.elim Unit _ i j))⟩
  | succ n ih => exact packing_product p ih

#print axioms same_reach
#print axioms test_distinct
#print axioms same_plant_product
#print axioms same_plant_repeat
#print axioms packing_lower
#print axioms packing_product
#print axioms packing_repeat
end ControllerAudit.Product
