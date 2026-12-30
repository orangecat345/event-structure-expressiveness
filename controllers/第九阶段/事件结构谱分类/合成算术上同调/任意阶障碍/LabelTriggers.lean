import Std
namespace Spectrum.History.Counter
namespace Universal

variable {V L E C : Type}

/-- T e i l: label l activates the incidence of v_i in e. -/
def Hit (u : L → Prop) (p : L → Prop) := ∃ l, p l ∧ u l

def Allowed (T : E → V → L → Prop) (D : E → L → Prop)
    (inEdge : E → V → Prop) (pivot : E → V) (active : E → Prop) (u : L → Prop) :=
  ∀ e, (¬(Hit u (T e (pivot e)) ∧ Hit u (D e))) ∧
    (active e → ¬ ∀ v, inEdge e v → Hit u (T e v))

def Proper (inEdge : E → V → Prop) (active : E → Prop) (c : V → C) :=
  ∀ e, active e → ∀ color, ¬ (∀ v, inEdge e v → c v = color)

theorem projectColor {T : E → V → L → Prop} {D : E → L → Prop}
    {inEdge : E → V → Prop} {pivot : E → V} {active : E → Prop}
    {primary : V → L} (fires : ∀ e v, inEdge e v → T e v (primary v))
    {assign : L → C}
    (legal : ∀ c, Allowed T D inEdge pivot active (fun j => assign j = c)) :
    Proper inEdge active (fun v => assign (primary v)) := by
  intro e on c h
  exact (legal c e).2 on (fun v k => ⟨_,fires e v k,h v k⟩)

theorem extendColor {T : E → V → L → Prop} {D : E → L → Prop}
    {inEdge : E → V → Prop} {pivot : E → V} {active : E → Prop}
    (c : V → C) (proper : Proper inEdge active c)
    {assign : L → C}
    (side : ∀ e j, D e j → assign j ≠ c (pivot e))
    (hit : ∀ e v j, T e v j → assign j = c v) :
    ∀ t, Allowed T D inEdge pivot active (fun j => assign j = t) := by
  intro t e
  constructor
  · rintro ⟨⟨i,h,q⟩,⟨j,d,z⟩⟩
    exact side e j d (z.trans (q.symm.trans (hit _ _ _ h)))
  · intro u all
    apply proper e u t
    intro v hv
    obtain ⟨j,r,g⟩ := all v hv
    exact (hit _ _ _ r).symm.trans g

theorem togglesInvisible {T : E → V → L → Prop} {D : E → L → Prop}
    {inEdge : E → V → Prop} {pivot : E → V} {a b : E → Prop} {u : L → Prop}
    (small : ∀ e, ¬ (a e ↔ b e) → ∃ v, inEdge e v ∧ ¬ Hit u (T e v)) :
    Allowed T D inEdge pivot a u ↔ Allowed T D inEdge pivot b u := by
  have h : ∀ e, (∀ v, inEdge e v → Hit u (T e v)) → (a e ↔ b e) := by
    intro e all
    apply Classical.byContradiction
    intro n
    obtain ⟨v,p,q⟩ := small e n
    exact q (all v p)
  exact ⟨fun u e => ⟨(u e).1, fun b q => (u e).2 ((h e q).mpr b) q⟩,
         fun u e => ⟨(u e).1, fun a q => (u e).2 ((h e q).mp a) q⟩⟩

theorem monochromeGadget (a b c d e : Bool) :
    (¬ (a = b ∧ b = c)) ∧ (¬ (a = b ∧ b = d)) ∧ (¬ (a = b ∧ b = e)) ∧
    (¬ (a = c ∧ c = e)) ∧ (¬ (a = d ∧ d = e)) ∧
    (¬ (b = c ∧ c = d)) ∧ (¬ (b = c ∧ c = e)) ∧ (¬ (b = d ∧ d = e)) ∧
    (¬ (c = d ∧ d = e)) ↔ a = c ∧ c = d ∧ b = e ∧ a ≠ b := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem clause (x y z ref : Bool) :
    (∃ aux : Bool, ¬(x = y ∧ y = aux) ∧ ¬((!aux) = z ∧ z = ref)) ↔
      x ≠ ref ∨ y ≠ ref ∨ z ≠ ref := by
  cases x <;> cases y <;> cases z <;> cases ref <;> decide

end Universal
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Universal.projectColor
#print axioms Spectrum.History.Counter.Universal.extendColor
#print axioms Spectrum.History.Counter.Universal.togglesInvisible
#print axioms Spectrum.History.Counter.Universal.monochromeGadget
#print axioms Spectrum.History.Counter.Universal.clause
