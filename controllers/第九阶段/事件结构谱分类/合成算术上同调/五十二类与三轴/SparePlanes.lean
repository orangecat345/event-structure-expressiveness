import Std
namespace Spectrum.History.Counter
namespace Tight

variable {X D S C : Type}

/-- A point on a local axis is fixed. A maximal face of the other two
    coincides with the entire support of every witness for it there. -/
def MaxAt (R : X → D → S → Prop) (x : X) (K : D → Prop) :=
  ∀ w, (∀ d, K d → R x d w) → ∀ d, R x d w → K d
def Horizontal (R : X → D → S → Prop) (H : X → Prop) (d : D) (w : S) :=
  ∀ x, H x → R x d w

theorem enterFace {R : X → D → S → Prop} {x : X} {K : D → Prop}
    {w : S} {d : D} {H : X → Prop}
    (m : MaxAt R x K) (v : ∀ y, K y → R x y w) (u : Horizontal R H d w)
    (k : H x) : K d := m w v d (u x k)

/-- If the horizontal plane contains an opposite arm, it cannot be one
    of the selected supplementary codes. -/
theorem oppositeArm {R : X → D → S → Prop} {x : X} {K : D → Prop}
    {w : S} {H : X → Prop} {J : D → Prop}
    (m : MaxAt R x K) (v : ∀ y, K y → R x y w)
    (u : ∀ d, J d → Horizontal R H d w) (k : H x)
    (no : ¬ ∀ d, J d → K d) : False :=
  no (fun d jd => enterFace m v (u d jd) k)

/-- If the remaining horizontal point is in the compulsory face, it
    either belongs to two common labels or can be extended to an arm of K. -/
theorem remainingArm {R : X → D → S → Prop} {x : X} {K : D → Prop}
    {w : S} {d : D} {H : X → Prop} (common : D → Prop)
    (m : MaxAt R x K) (v : ∀ y, K y → R x y w) (u : Horizontal R H d w)
    (k : H x) (notCommon : ∀ y, K y → ¬ common y)
    (arm : K d → ¬ common d → ∃ J : D → Prop, J d ∧ (∀ y, J y → K y) ∧
      (∀ t, Horizontal R H d t → ¬ ∀ y, J y → R x y t)) : False := by
  have a := enterFace m v u k
  obtain ⟨J,_,ab,ex⟩ := arm a (notCommon d a)
  exact ex w u (fun y jy => v y (ab y jy))

theorem assignClass (R : X → D → S → Prop) (H : X → Prop)
    (f : D → C) (move : S → C)
    (reach : ∀ d w, Horizontal R H d w → move w = f d)
    {w v : S} {d y : D} (a : Horizontal R H d w) (b : Horizontal R H y v)
    (g : f d ≠ f y) : w ≠ v := by
  intro h
  subst v
  exact g ((reach d w a).symm.trans (reach y w b))

theorem privateGrid {Z Y L M : Type} (read : S → Z → Bool × (L × M))
    (tag : Bool → X → L) (row : Bool → Y → M)
    {s t : Bool} {x u : X} {y v : Y} {z : Z} {w : S}
    (a : read w z = (s,tag s x,row s y))
    (b : read w z = (t,tag t u,row t v))
    (tx : s = t → tag s x = tag s u → x = u)
    (ty : s = t → row s y = row s v → y = v) :
    s = t ∧ x = u ∧ y = v := by
  have d := a.symm.trans b
  have e : s = t := congrArg Prod.fst d
  subst t
  have h : (tag s x,row s y) = (tag s u,row s v) := congrArg Prod.snd d
  exact ⟨rfl,tx rfl (congrArg Prod.fst h),ty rfl (congrArg Prod.snd h)⟩

end Tight
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Tight.enterFace
#print axioms Spectrum.History.Counter.Tight.oppositeArm
#print axioms Spectrum.History.Counter.Tight.remainingArm
#print axioms Spectrum.History.Counter.Tight.assignClass
#print axioms Spectrum.History.Counter.Tight.privateGrid
