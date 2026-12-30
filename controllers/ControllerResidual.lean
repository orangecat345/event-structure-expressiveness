import ControllerPacking

/-!
No gratuitous history at minimum finite code count when the legal input
set is determined by the reachable code. Full permission reporting implies
the hypothesis. The new representation uses residual functions only as
names for the image of the old reachable codes.
-/
namespace ControllerAudit.Product.Residual

variable {C S A O : Type}
variable (D : Device C S A O) (gate : S → A → Bool)

def Aligned : Prop :=
  ∀ c s, Reach D c s → ∀ a, gate s a = true ↔ ∃ d, D.legal c a d

def future (s : S) : List A → Option O
  | [] => some (D.output s)
  | a::w =>
      if gate s a then
        match D.next s a with
        | none => none
        | some t => future t w
      else none

def residual : Device C (List A → Option O) A O where
  resetCut := D.resetCut
  resetCode := future D gate D.resetCode
  legal := D.legal
  next s a := some (fun w => s (a::w))
  expected := D.expected
  output s := (s []).getD (D.output D.resetCode)

theorem same_plant : SamePlant D (residual D gate) :=
  ⟨rfl,fun _ _ _ => Iff.rfl,fun _ => rfl⟩

theorem map_step {s t : S} {a : A}
    (onPath : gate s a = true) (step : D.next s a = some t) :
    (residual D gate).next (future D gate s) a = some (future D gate t) := by
  apply congrArg some
  funext w
  simp [future,onPath,step]

theorem factor (ok : Correct D) (mask : Aligned D gate)
    {c : C} {s t : S} (hs : Reach D c s) (ht : Reach D c t) :
    future D gate s = future D gate t := by
  funext w
  induction w generalizing c s t with
  | nil => simp [future,(ok c s hs).1,(ok c t ht).1]
  | cons a w ih =>
    by_cases move : ∃ d, D.legal c a d
    · have left := (mask c s hs a).mpr move
      have right := (mask c t ht a).mpr move
      obtain ⟨d,edge⟩ := move
      obtain ⟨x,e⟩ := (ok _ _ hs).2 a d edge
      obtain ⟨y,f⟩ := (ok _ _ ht).2 a d edge
      simpa [future,left,right,e,f] using ih (.fire hs edge e) (.fire ht edge f)
    · have left : gate s a ≠ true := fun t => move ((mask c s hs a).mp t)
      have right : gate t a ≠ true := fun h => move ((mask c t ht a).mp h)
      simp [future,left,right]

theorem image_iff (ok : Correct D) (mask : Aligned D gate)
    (c : C) (u : List A → Option O) :
    Reach (residual D gate) c u ↔ ∃ s, Reach D c s ∧ future D gate s = u := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_,.start,rfl⟩
    | @fire c d s t a _ edge step ih =>
      obtain ⟨i,h,rfl⟩ := ih
      obtain ⟨j,e⟩ := (ok _ _ h).2 a d edge
      have onPath := (mask _ _ h a).mpr ⟨d,edge⟩
      have next := map_step D gate onPath e
      exact ⟨j,.fire h edge e,Option.some.inj (next.symm.trans step)⟩
  · rintro ⟨s,h,rfl⟩
    induction h with
    | start => exact .start
    | @fire c d s t a h edge step ih =>
      have onPath := (mask c s h a).mpr ⟨d,edge⟩
      exact .fire (a:=a) ih edge (map_step D gate onPath step)

theorem collapse (ok : Correct D) (mask : Aligned D gate) :
    Correct (residual D gate) ∧ Fits 1 (Reach (residual D gate)) := by
  constructor
  · intro c u h
    obtain ⟨s,p,rfl⟩ := (image_iff D gate ok mask _ _).mp h
    refine ⟨?_,fun _ _ _ => ⟨_,rfl⟩⟩
    simpa [residual,future] using (ok c s p).1
  · apply (one_code _).mpr
    intro c u v hu hv
    obtain ⟨s,p,rfl⟩ := (image_iff D gate ok mask _ _).mp hu
    obtain ⟨t,q,rfl⟩ := (image_iff D gate ok mask _ _).mp hv
    exact factor D gate ok mask p q

/-- Strict reduction whenever two distinct raw codes witness the same cut.
Surjectivity on reachable codes is given separately by image_iff. -/
theorem strict (ok : Correct D) (mask : Aligned D gate)
    (split : ¬ Fits 1 (Reach D)) :
    ∃ c s t, Reach D c s ∧ Reach D c t ∧ s ≠ t ∧ future D gate s = future D gate t := by
  apply Classical.byContradiction
  intro no
  apply split
  apply (one_code _).mpr
  intro c s t h k
  apply Classical.byContradiction
  intro ne
  exact no ⟨c,s,t,h,k,ne,factor D gate ok mask h k⟩

theorem from_reports (ok : Correct D) (read : O → A → Bool)
    (exactReport : ∀ c a, read (D.expected c) a = true ↔ ∃ d, D.legal c a d) :
    Aligned D (fun s => read (D.output s)) := by
  intro c s h a
  change read (D.output s) a = true ↔ _
  rw [(ok c s h).1]
  exact exactReport c a

#print axioms same_plant
#print axioms map_step
#print axioms factor
#print axioms image_iff
#print axioms collapse
#print axioms strict
#print axioms from_reports
end ControllerAudit.Product.Residual
