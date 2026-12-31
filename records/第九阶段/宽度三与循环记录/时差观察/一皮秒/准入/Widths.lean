import Profiles
open Admission Actual

/-! Widths tied to a corner, with a permitted perturbation. Closing an
    input assumption is different from allowing two arbitrary widths. -/
namespace Widths
variable (p : Paths)

def band (W e J : Int) :=
  ∀ j x y : Int, 0 ≤ j → j ≤ J →
    W-e ≤ x → x ≤ W+e → W-e ≤ y → y ≤ W+e → one p.H (run p j x y)

def dataBand (W e J D su ho : Int) : Prop :=
  band p W e J ∧
  ∀ j x y d a b : Int, 0 ≤ j → j ≤ J →
    W-e ≤ x → x ≤ W+e → W-e ≤ y → y ≤ W+e →
    0 ≤ d → d ≤ D → run p j x y = [(a,b)] → sampled su ho d a

variable {W e J D su ho : Int}

theorem band_iff (q : Fit p) (hJ : 0 ≤ J) (he : 0 ≤ e) (hW : base p ≤ W) :
    band p W e J ↔ safe p (W-e) J := by
  constructor
  · intro h
    rw [safe_iff p q hJ]
    have hp : base p ≤ W-e := by
      apply Classical.byContradiction; intro n
      have bad := h 0 (base p-1) (base p-1) (Int.le_refl _) hJ
        (by omega) (by omega) (by omega) (by omega)
      rw [first_short p q,one_iff] at bad
      omega
    refine ⟨hp,?_⟩
    apply Classical.byContradiction; intro n
    have a := q.enough
    have b := q.barrier
    have l := split_at_edge p q (x:=W-e) (y:=W-e) (by omega) (by omega)
    obtain ⟨_,_,r,_⟩ := h (W-e+gap p) (W-e) (W-e) (by omega) (by omega)
      (Int.le_refl _) (by omega) (Int.le_refl _) (by omega)
    rw [r] at l
    simp at l
  · intro a j x y hj hi hx _ hy _
    exact a j x y hj hi hx hy

theorem data_iff (q : Fit p) (hJ : 0 ≤ J) (he : 0 ≤ e) (hW : base p ≤ W)
    (hD : 0 ≤ D) (z : 0 < su+ho) :
    dataBand p W e J D su ho ↔ allowed p (W-e) J D su ho := by
  constructor
  · rintro ⟨a,r⟩
    rw [allowed_iff p q hJ hD z]
    rw [band_iff p q hJ he hW,safe_iff p q hJ] at a
    obtain ⟨hj,hi,hmin⟩ := at_floor p q hJ
    have act := steady p q hj (x:=W) (y:=W) (by omega) (by omega) (by omega)
    have w := r _ W W D _ _ hj hi (by omega) (by omega) (by omega) (by omega)
      hD (Int.le_refl _) act
    rw [sampled_iff z,hmin] at w
    exact ⟨a.1,a.2,w⟩
  · rintro ⟨a,r⟩
    refine ⟨(band_iff p q hJ he hW).mpr a,?_⟩
    intro j x y d v w hj hi hx _ hy _ hd hz h
    exact r j x y d v w hj hi hx hy hd hz h

/-- J is nominal absolute skew. A signed external error radius eta extends
    each end of the closed interval by exactly eta. -/
theorem signed_reach (J eta z : Int) (hJ : 0 ≤ J) (ht : 0 ≤ eta) :
    (∃ s : Int, -J ≤ s ∧ s ≤ J ∧ -eta ≤ z-s ∧ z-s ≤ eta) ↔
      -(J+eta) ≤ z ∧ z ≤ J+eta := by
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro _
    exact ⟨max (-J) (min J z),by omega⟩

def LeadI (e J : Int) :=
  band b0I 292 e J ∧ band b1I 233 e J ∧ band b2I 122 e J ∧ band b3I 121 e J
def LeadJ (e J : Int) :=
  band b0J 292 e J ∧ band b1J 233 e J ∧ band b2J 122 e J ∧ band b3J 121 e J

theorem first_iff (hj : 0 ≤ J) (he : 0 ≤ e) :
    LeadI e J ↔ e ≤ 49 ∧ J+e ≤ 155 := by
  unfold LeadI
  rw [band_iff _ (W:=292) fit_b0I hj he (by decide),use_b0I hj,
      band_iff _ (W:=233) fit_b1I hj he (by decide),use_b1I hj,
      band_iff _ (W:=122) fit_b2I hj he (by decide),use_b2I hj,
      band_iff _ (W:=121) fit_b3I hj he (by decide),use_b3I hj]
  omega

theorem second_iff (hj : 0 ≤ J) (he : 0 ≤ e) :
    LeadJ e J ↔ e ≤ 49 ∧ J+e ≤ 156 := by
  unfold LeadJ
  rw [band_iff _ (W:=292) fit_b0J hj he (by decide),use_b0J hj,
      band_iff _ (W:=233) fit_b1J hj he (by decide),use_b1J hj,
      band_iff _ (W:=122) fit_b2J hj he (by decide),use_b2J hj,
      band_iff _ (W:=121) fit_b3J hj he (by decide),use_b3J hj]
  omega

theorem loop_iff {eta : Int} (hj : 0 ≤ J) (he : 0 ≤ e) (ht : 0 ≤ eta) :
    (LeadI e (J+eta) ∧ LeadJ e (J+eta)) ↔ e ≤ 49 ∧ J+e+eta ≤ 155 := by
  rw [first_iff (by omega) he,second_iff (by omega) he]
  omega

def Front (e J D : Int) :=
  (dataBand f0I 292 e J D (28) (3) ∧ dataBand f0I 292 e J D (42) (-13)) ∧
  (dataBand f0J 292 e J D (28) (3) ∧ dataBand f0J 292 e J D (42) (-13)) ∧
  (dataBand f1I 233 e J D (24) (-5) ∧ dataBand f1I 233 e J D (30) (-11)) ∧
  (dataBand f1J 233 e J D (24) (-5) ∧ dataBand f1J 233 e J D (30) (-11)) ∧
  (dataBand f2I 122 e J D (19) (-10) ∧ dataBand f2I 122 e J D (15) (-6)) ∧
  (dataBand f2J 122 e J D (19) (-10) ∧ dataBand f2J 122 e J D (15) (-6)) ∧
  (dataBand f3I 121 e J D (16) (-8) ∧ dataBand f3I 121 e J D (12) (-4)) ∧
  (dataBand f3J 121 e J D (16) (-8) ∧ dataBand f3J 121 e J D (12) (-4))

theorem front_iff (hj : 0 ≤ J) (he : 0 ≤ e) (hd : 0 ≤ D) :
    Front e J D ↔ e ≤ 52 ∧ J+e ≤ 161 ∧ D ≤ max 79 (239-J) := by
  unfold Front
  rw [data_iff _ (W:=292) (su:=28) (ho:=3) fit_f0I hj he (by decide) hd (by decide),
      data_iff _ (W:=292) (su:=42) (ho:=-13) fit_f0I hj he (by decide) hd (by decide),
      data_iff _ (W:=292) (su:=28) (ho:=3) fit_f0J hj he (by decide) hd (by decide),
      data_iff _ (W:=292) (su:=42) (ho:=-13) fit_f0J hj he (by decide) hd (by decide),
      data_iff _ (W:=233) (su:=24) (ho:=-5) fit_f1I hj he (by decide) hd (by decide),
      data_iff _ (W:=233) (su:=30) (ho:=-11) fit_f1I hj he (by decide) hd (by decide),
      data_iff _ (W:=233) (su:=24) (ho:=-5) fit_f1J hj he (by decide) hd (by decide),
      data_iff _ (W:=233) (su:=30) (ho:=-11) fit_f1J hj he (by decide) hd (by decide),
      data_iff _ (W:=122) (su:=19) (ho:=-10) fit_f2I hj he (by decide) hd (by decide),
      data_iff _ (W:=122) (su:=15) (ho:=-6) fit_f2I hj he (by decide) hd (by decide),
      data_iff _ (W:=122) (su:=19) (ho:=-10) fit_f2J hj he (by decide) hd (by decide),
      data_iff _ (W:=122) (su:=15) (ho:=-6) fit_f2J hj he (by decide) hd (by decide),
      data_iff _ (W:=121) (su:=16) (ho:=-8) fit_f3I hj he (by decide) hd (by decide),
      data_iff _ (W:=121) (su:=12) (ho:=-4) fit_f3I hj he (by decide) hd (by decide),
      data_iff _ (W:=121) (su:=16) (ho:=-8) fit_f3J hj he (by decide) hd (by decide),
      data_iff _ (W:=121) (su:=12) (ho:=-4) fit_f3J hj he (by decide) hd (by decide)]
  change (test_f0I (292-e) J D ∧
          test_f0J (292-e) J D ∧
          test_f1I (233-e) J D ∧
          test_f1J (233-e) J D ∧
          test_f2I (122-e) J D ∧
          test_f2J (122-e) J D ∧
          test_f3I (121-e) J D ∧
          test_f3J (121-e) J D) ↔ _
  rw [use_f0I hj hd,
      use_f0J hj hd,
      use_f1I hj hd,
      use_f1J hj hd,
      use_f2I hj hd,
      use_f2J hj hd,
      use_f3I hj hd,
      use_f3J hj hd]
  omega

theorem common_iff {eta : Int} (hj : 0 ≤ J) (he : 0 ≤ e) (ht : 0 ≤ eta) (hd : 0 ≤ D) :
    (Front e (J+eta) D ∧ LeadI e (J+eta) ∧ LeadJ e (J+eta)) ↔
      e ≤ 49 ∧ J+e+eta ≤ 155 ∧ D ≤ max 79 (239-(J+eta)) := by
  rw [front_iff (by omega) he hd,loop_iff hj he ht]
  omega

#print axioms band_iff
#print axioms data_iff
#print axioms signed_reach
#print axioms first_iff
#print axioms second_iff
#print axioms loop_iff
#print axioms front_iff
#print axioms common_iff
end Widths
