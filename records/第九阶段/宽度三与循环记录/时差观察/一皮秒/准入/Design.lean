import Entry
open Directed Entry
namespace Sizing
/- Lower envelopes of admissible pulse widths at fixed signed skew limits.
   An endpoint is a sufficient contractual pair, not a delay-cell design. -/

variable {X Y U V D a b c d : Int}

def cap (a b c d U V : Int) (p : Int × Int) : Prop :=
  let x := max a (U-c)
  let y := max a (V-d)
  p = (x,max y 131) ∨ p = (max x 132,y) ∨
    (U=0 ∧ p = (max x 131,max y b))

def baseMenu (a b c d U V X Y : Int) :=
  ∃ p, cap a b c d U V p ∧ p.1 ≤ X ∧ p.2 ≤ Y

theorem menu_iff :
    baseMenu a b c d U V X Y ↔
      width a b X Y U ∧ U ≤ X+c ∧ V ≤ Y+d := by
  unfold baseMenu cap width
  dsimp only
  constructor
  · rintro ⟨p,r,h,k⟩
    rcases r with r|r|⟨u,r⟩ <;> subst p <;> dsimp only at h k <;> omega
  · rintro ⟨⟨h,k,r⟩,m,n⟩
    rcases r with r|r|r
    · exact ⟨_, Or.inl rfl,by dsimp; omega,by dsimp; omega⟩
    · exact ⟨_, Or.inr (Or.inl rfl),by dsimp; omega,by dsimp; omega⟩
    · exact ⟨_, Or.inr (Or.inr ⟨r.2.1,rfl⟩),by dsimp; omega,by dsimp; omega⟩

theorem pins_menu (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D) :
    PinsIn X Y U V D ↔ baseMenu 47 76 40 41 U V X Y ∧ D ≤ Latest U V := by
  rw [pinsIn_iff hu hv hd,menu_iff]
  simp only [and_assoc]

theorem loop_menu (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ClosedIn X Y U V ↔ baseMenu 52 82 33 34 U V X Y := by
  rw [closedIn_iff hu hv,menu_iff]

theorem common_menu (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D) :
    (PinsIn X Y U V D ∧ ClosedIn X Y U V) ↔
    baseMenu 52 82 33 34 U V X Y ∧ D ≤ Latest U V := by
  rw [Entry.both_iff hu hv hd,menu_iff]
  simp only [and_assoc]

theorem example_min_sum :
    (PinsIn 52 131 85 85 154 ∧ ClosedIn 52 131 85 85) ∧
    (∀ x y, PinsIn x y 85 85 154 → ClosedIn x y 85 85 → 183 ≤ x+y) ∧
    (∀ w, PinsIn w w 85 85 154 → ClosedIn w w 85 85 → 262 ≤ w+w) := by
  refine ⟨?_,?_,?_⟩
  · rw [Entry.both_iff (by decide) (by decide) (by decide)]
    unfold width Latest
    decide
  · intro x y _ h
    rw [closedIn_iff (by decide) (by decide)] at h
    unfold width at h
    omega
  · intro x _ h
    rw [closedIn_iff (by decide) (by decide)] at h
    unfold width at h
    omega

#print axioms menu_iff
#print axioms pins_menu
#print axioms loop_menu
#print axioms common_menu
#print axioms example_min_sum
end Sizing
