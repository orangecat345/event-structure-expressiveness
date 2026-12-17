import Std

namespace Sensors
variable {A B : Type}

-- a fires after d,c,cb. b fires after empty,c,ca.
-- The two anchor digits are false (empty) and true (d).
def Repair (ad ac ax : A) (be bc byy : B) : Prop :=
  ∃ (a : Bool → A → Bool) (b : Bool → B → Bool),
    a true ad = false ∧ b false be = true ∧ b true bc = true ∧
    a true ax = b (a true ac) byy

theorem criterion (ad ac ax : A) (be bc byy : B) :
    Repair ad ac ax be bc byy ↔
    ax ≠ ad ∨ byy ≠ be ∨ (ac ≠ ad ∧ byy ≠ bc) := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,hc,h⟩
    by_cases x : ax = ad
    · subst ax
      by_cases y : byy = be
      · subst byy
        right; right
        have t : a true ac = true := by
          cases z : a true ac with
          | true => rfl
          | false => simp [ha,z,hb] at h
        exact ⟨fun eq => by subst ac; simp [ha] at t,
               fun eq => by subst bc; simp [ha,t,hc] at h⟩
      · exact .inr (.inl y)
    · exact .inl x
  · rintro (hx | hy | ⟨hu,hv⟩)
    · exact ⟨fun _ v => decide (v ≠ ad), fun _ _ => true, by simp [hx]⟩
    · exact ⟨fun _ _ => false, fun q v => q || decide (v = be), by simp [hy]⟩
    · by_cases hx : ax = ad
      · exact ⟨fun _ v => decide (v ≠ ad), fun q v => !q || decide (v = bc),
          by simp [hx,hu,hv]⟩
      · exact ⟨fun _ v => decide (v ≠ ad), fun _ _ => true, by simp [hx]⟩

#print axioms criterion
end Sensors
