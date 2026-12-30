import SectionBound
namespace Spectrum.History.Counter

namespace TwoCover
variable {X Y Z Q : Type}

def ConstOn (h : Y → Q) (F : Y → Prop) : Prop := ∃ q, ∀ y, F y → h y = q

theorem whole_face {R : X → Y → Q → Prop} {x : X} {h k : Y → Q}
    (full : Acts (fun y x => R x y))
    (dis : ∀ i j, h i ≠ k j) (decomp : ∀ y q, R x y q ↔ q = h y ∨ q = k y)
    (F : Y → Prop) :
    Face (fun y x => R x y) F ↔ ConstOn h F ∨ ConstOn k F := by
  rw [singleton x full]
  constructor
  · rintro ⟨q,w⟩
    by_cases z : ∃ y, h y = q
    · obtain ⟨a,e⟩ := z
      refine .inl ⟨q,?_⟩
      intro b u
      rcases (decomp b q).mp (w b u) with p|p
      · exact p.symm
      · exact False.elim (dis a b (e.trans p))
    · refine .inr ⟨q,?_⟩
      intro b u
      rcases (decomp b q).mp (w b u) with p|p
      · exact False.elim (z ⟨b,p.symm⟩)
      · exact p.symm
  · rintro (⟨q,a⟩|⟨q,b⟩)
    · exact ⟨q,fun y e => (decomp _ _).mpr (.inl (a y e).symm)⟩
    · exact ⟨q,fun y e => (decomp _ _).mpr (.inr (b y e).symm)⟩

theorem fork_partition {R : X → Y → Q → Prop} (xmove : Acts (fun y x => R x y))
    (ymove : Acts R) (width : WidthTwo R) {x p n}
    (a : Bond R x p) (b : Bond R x n) (apart : ∀ i j q, R p i q → R n j q → False) :
    ∃ h k : Y → Q, (∀ i j, h i ≠ k j) ∧
      (∀ i j (f : Q → Q), (∀ t q, R t i q → R t j (f q)) →
        f (h i) = h j ∧ f (k i) = k j) ∧
      (∀ F, Face (fun y x => R x y) F ↔ ConstOn h F ∨ ConstOn k F) := by
  obtain ⟨h,k,_,d,c,g⟩ := sheets ymove width a b apart
  exact ⟨h,k,d,g,whole_face xmove d c⟩

theorem directed {R : X → Y → Q → Prop} {x p n : X} {h k : Y → Q}
    (decomp : ∀ y q, R x y q ↔ q = h y ∨ q = k y)
    (other : ∀ y, R n y (k y)) (apart : ∀ i j q, R p i q → R n j q → False)
    {F : X → Prop} {f : Q → Q}
    (step : ∀ y q, Fiber R F y q → R x y (f q) ∧ R p y (f q)) {y q}
    (s : Fiber R F y q) : f q = h y := by
  obtain ⟨a,b⟩ := step y q s
  rcases (decomp y _).mp a with ok|bad
  · exact ok
  · exact False.elim (apart y y (k y) (bad ▸ b) (other y))

theorem common_refinement {R : X → Y → Q → Prop} {H : X → Prop} {f g : Q → Q}
    (s : Y → Q) (live : ∀ y, Fiber R H y (s y))
    (t : Y → Q) (u : Y → Q)
    (path : ∀ y q, Fiber R H y q → f q = t y)
    (path' : ∀ y q, Fiber R H y q → g q = u y) {i j} (e : s i = s j) :
    (t i,u i) = (t j,u j) := by
  have a := path i _ (live i)
  have b := path' i _ (live i)
  rw [e,path j _ (live j)] at a
  rw [e,path' j _ (live j)] at b
  exact Prod.ext a.symm b.symm

/-- If two sections agree at one point, the third component
    cannot flip that agreement while transporting them. -/
theorem stable_alignment {h k : Z → Q}
    (moveBoth : ∀ z v, ∃ f : Q → Q, f (h z) = h v ∧ f (k z) = k v)
    {z} (same : h z = k z) (v) : h v = k v := by
  obtain ⟨f,a,b⟩ := moveBoth z v
  exact a.symm.trans ((congrArg f same).trans b)

theorem rectangle {a b : X} {s t : Y} {P : X → Y → Q}
    (xclass : ∀ y, P a y = P b y) (yclass : ∀ x, P x s = P x t) : P a s = P b t :=
  (xclass s).trans (yclass b)

theorem strict_rect {H : X → Prop} {K : Y → Prop} {Q' : X → Y → Q}
    (present : ∃ y, K y) (missing : ∀ y, ¬ ConstOn (fun x => Q' x y) H) :
    ¬ ConstOn (fun v : X × Y => Q' v.1 v.2) (fun v => H v.1 ∧ K v.2) := by
  rintro ⟨q,h⟩
  obtain ⟨y,b⟩ := present
  exact missing y ⟨q,fun x a => h (x,y) ⟨a,b⟩⟩

theorem split_row {P Q' : X → Y → Q} {a b : X} {s : Y}
    (peq : ∀ y, P a y = P b y)
    (back : ∀ y, ∃ d : Q → Q, ∀ x, d (Q' x y) = Q' x s)
    (ne : Q' a s ≠ Q' b s) (y) :
    P a y = P b y ∧ (P a y,Q' a y) ≠ (P b y,Q' b y) := by
  refine ⟨peq y,?_⟩
  intro e
  obtain ⟨d,h⟩ := back y
  exact ne ((h a).symm.trans ((congrArg d (congrArg Prod.snd e)).trans (h b)))

end TwoCover
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.TwoCover.whole_face
#print axioms Spectrum.History.Counter.TwoCover.fork_partition
#print axioms Spectrum.History.Counter.TwoCover.directed
#print axioms Spectrum.History.Counter.TwoCover.common_refinement
#print axioms Spectrum.History.Counter.TwoCover.stable_alignment
#print axioms Spectrum.History.Counter.TwoCover.rectangle
#print axioms Spectrum.History.Counter.TwoCover.strict_rect
#print axioms Spectrum.History.Counter.TwoCover.split_row
