import PooledReach
namespace Spectrum.History.Counter
namespace Visible

variable {S Z W A B D I : Type}

inductive Actual (t : A → S → S → Prop) (u : B → Z → Z → Prop)
    (f : Z → A → I → I) (π : I → I) (s : S) (z : Z) (i : I) : S → Z → I → Prop
  | root : Actual t u f π s z i s z i
  | action {a x y v j} : Actual t u f π s z i x v j → t a x y →
      Actual t u f π s z i y v (f v a j)
  | move {b x v w j} : Actual t u f π s z i x v j → u b v w →
      Actual t u f π s z i x w (π j)

variable {t : A → S → S → Prop} {u : B → Z → Z → Prop} {f : Z → A → I → I}
  {π : I → I} {s x : S} {z v : Z} {i j : I}

theorem exitExists (conn : Strong u) (two : ∃ x y : Z, x ≠ y) (v : Z) :
    ∃ b w, u b v w := by
  apply Classical.byContradiction
  intro contra
  have h : ∀ t, t = v := conn (fun t => t = v)
    (by intro b a w ha hw; subst a; exact False.elim (contra ⟨b,w,hw⟩)) v rfl
  obtain ⟨a,b,hne⟩ := two
  exact hne ((h a).trans (h b).symm)

theorem everyPrimary (conn : Strong u) (two : ∃ x y : Z, x ≠ y)
    (idem : ∀ j, π (π j) = π j) (h : Actual t u f π s z i x v j) :
    ∀ w, Actual t u f π s z i x w (π j) := by
  obtain ⟨b,y,e⟩ := exitExists conn two v
  refine conn (fun w => Actual t u f π s z i x w (π j)) ?_ y (.move h e)
  intro d a w h₀ h₁
  have h₂ := Actual.move h₀ h₁
  rw [idem] at h₂
  exact h₂

theorem transport {q : D → W → W → Prop} {g : W → A → I → I} {m : W → Z}
    (conn : Strong u) (two : ∃ x y : Z, x ≠ y)
    (idem : ∀ j, π (π j) = π j) (row : ∀ w, f (m w) = g w)
    {y w : W} (h : Actual t q g π s y i x w j) :
    Actual t u f π s (m y) i x (m w) j := by
  induction h with
  | root => exact .root
  | action _ e ih => rw [← row]; exact .action ih e
  | move _ _ ih => exact everyPrimary conn two idem ih _

theorem primaryAll {q : D → W → W → Prop} {g : W → A → I → I} {m : W → Z}
    (conn : Strong u) (two : ∃ x y : Z, x ≠ y)
    (idem : ∀ j, π (π j) = π j) (row : ∀ w, f (m w) = g w)
    {y w : W} (h : Actual t q g π s y i x w j) (clean : π j = j) :
    ∀ a, Actual t u f π s (m y) i x a j := by
  have h' := everyPrimary conn two idem (transport conn two idem row h)
  rwa [clean] at h'

theorem correctLift {H : Z → I → S → Prop}
    (start : H z i s) (action : ∀ {a v x y k}, H v k x → t a x y → H v (f v a k) y)
    (inc : ∀ {v k x}, H v k x → ∀ w, H w (π k) x)
    (h : Actual t u f π s z i x v j) : H v j x := by
  induction h with
  | root => exact start
  | action _ e ih => exact action ih e
  | move _ _ ih => exact inc ih _

end Visible
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Visible.exitExists
#print axioms Spectrum.History.Counter.Visible.everyPrimary
#print axioms Spectrum.History.Counter.Visible.transport
#print axioms Spectrum.History.Counter.Visible.primaryAll
#print axioms Spectrum.History.Counter.Visible.correctLift
