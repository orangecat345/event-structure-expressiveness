import Std
namespace Spectrum.History.Counter
namespace FaceSpectrum

/-- Entries are supply minus demand, from bottom to top. -/
def residual (h : Int) : List Int → Int
  | [] => 0
  | b :: bs => b + min (residual h bs) (h * residual h bs)

/-- The linear test with successive multipliers. -/
inductive Test (h : Int) : List Int → Int → Prop where
  | nil : Test h [] 0
  | step {bs : List Int} {t u : Int} (b : Int) :
       Test h bs t → 1 ≤ u → u ≤ h → Test h (b :: bs) (b + u*t)

inductive Extreme (h : Int) : List Int → Int → Prop where
  | nil : Extreme h [] 0
  | step {bs : List Int} {t u : Int} (b : Int) :
       Extreme h bs t → (u = 1 ∨ u = h) → Extreme h (b :: bs) (b + u*t)

variable {h t : Int} {L : List Int}

theorem attained (h : Int) (L : List Int) : Extreme h L (residual h L) := by
  induction L with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [residual]
    by_cases q : residual h bs ≤ h * residual h bs
    · rw [Int.min_eq_left q]
      simpa using Extreme.step (u := 1) b ih (.inl rfl)
    · rw [Int.min_eq_right (show h * residual h bs ≤ residual h bs by omega)]
      exact .step b ih (.inr rfl)

theorem allowed (hh : 1 ≤ h) (p : Extreme h L t) : Test h L t := by
  induction p with
  | nil => exact .nil
  | step b _ a ih =>
    rcases a with rfl|rfl
    · exact .step b ih (by omega) hh
    · exact .step b ih hh (by omega)

theorem testBound (p : Test h L t) : residual h L ≤ t := by
  induction p with
  | nil => exact Int.le_refl _
  | @step bs r u b _ a c ih =>
    simp only [residual]
    have j := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ u by omega)
    by_cases z : 0 ≤ residual h bs
    · have w := Int.mul_le_mul_of_nonneg_right a z
      rw [Int.one_mul] at w
      omega
    · have w := Int.mul_le_mul_of_nonpos_right c (show residual h bs ≤ 0 by omega)
      omega

theorem integerDual (hh : 1 ≤ h) :
    0 ≤ residual h L ↔ ∀ r, Test h L r → 0 ≤ r := by
  constructor
  · exact fun a _ b => Int.le_trans a (testBound b)
  · exact fun p => p _ (allowed hh (attained h L))

theorem failedDual (hh : 1 ≤ h) :
    residual h L < 0 ↔ ∃ r, Extreme h L r ∧ r < 0 := by
  constructor
  · exact fun p => ⟨_,attained h L,p⟩
  · rintro ⟨_,a,b⟩
    exact Int.lt_of_le_of_lt (testBound (allowed hh a)) b

theorem residualScale (h : Int) (L : List Int) (m : Int) (hm : 0 ≤ m) :
    residual h (L.map (fun x => m*x)) = m * residual h L := by
  induction L with
  | nil => simp [residual]
  | cons b bs ih =>
    simp only [List.map_cons,residual,ih]
    rw [Int.mul_add,← Int.mul_assoc,Int.mul_comm h m,Int.mul_assoc]
    by_cases a : residual h bs ≤ h * residual h bs
    · rw [Int.min_eq_left a,Int.min_eq_left (Int.mul_le_mul_of_nonneg_left a hm)]
    · have z : h * residual h bs ≤ residual h bs := by omega
      rw [Int.min_eq_right z,Int.min_eq_right (Int.mul_le_mul_of_nonneg_left z hm)]

inductive Lower : List Int → List Int → Prop where
  | nil : Lower [] []
  | cons {b c : Int} {bs cs : List Int} : b ≤ c → Lower bs cs → Lower (b::bs) (c::cs)

theorem residualMono (hh : 1 ≤ h) {M : List Int} (p : Lower L M) :
    residual h L ≤ residual h M := by
  induction p with
  | nil => exact Int.le_refl _
  | cons a _ ih =>
    have w := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ h by omega)
    simp only [residual]
    omega

theorem residualAdd (hh : 1 ≤ h) (L M : List Int) (p : L.length = M.length) :
    residual h L + residual h M ≤ residual h (List.zipWith (· + ·) L M) := by
  induction L generalizing M with
  | nil => cases M with
    | nil => simp [residual]
    | cons _ _ => simp at p
  | cons b bs ih =>
    cases M with
    | nil => simp at p
    | cons c cs =>
      have a := ih cs (by simpa using p)
      have z := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ h by omega)
      rw [Int.mul_add] at z
      simp only [List.zipWith,residual]
      omega

end FaceSpectrum
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.FaceSpectrum.attained
#print axioms Spectrum.History.Counter.FaceSpectrum.allowed
#print axioms Spectrum.History.Counter.FaceSpectrum.testBound
#print axioms Spectrum.History.Counter.FaceSpectrum.integerDual
#print axioms Spectrum.History.Counter.FaceSpectrum.failedDual
#print axioms Spectrum.History.Counter.FaceSpectrum.residualScale
#print axioms Spectrum.History.Counter.FaceSpectrum.residualMono
#print axioms Spectrum.History.Counter.FaceSpectrum.residualAdd
