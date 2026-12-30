import TightRow
namespace Spectrum.History.Counter
namespace Catalytic
open FaceSpectrum
open Classical
noncomputable section

variable {X Y : Type}

def val (M : List Y) (w : Y → Nat) := (M.map w).sum

theorem valMono {a b : Y → Nat} (p : ∀ y, a y ≤ b y) (M : List Y) :
    val M a ≤ val M b := by
  induction M with
  | nil => exact Nat.le_refl _
  | cons y M ih => exact Nat.add_le_add (p y) ih

theorem valEq {a b : Y → Nat} (p : ∀ y, a y ≤ b y)
    {M : List Y} (q : val M b ≤ val M a) (y : Y) (m : y ∈ M) : a y = b y := by
  induction M with
  | nil => contradiction
  | cons z M ih =>
    have t := valMono p M
    have g := p z
    change b z + val M b ≤ a z + val M a at q
    rcases List.mem_cons.mp m with rfl|k
    · omega
    · exact ih (by omega) k

theorem scaleVal (n : Nat) (M : List Y) (a : Y → Nat) :
    val M (fun y => n * a y) = n * val M a := by
  induction M with
  | nil => simp [val]
  | cons y M ih =>
    simp only [val,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

def Meets (F : Y → X → Prop) (y : Y) := ∃ x, F y x

/-- h,k are the two single-face weight bounds after clearing denominators. -/
structure Full (L : List X) (M : List Y) (u : X → Nat) (v : Y → Nat)
    (h k : Nat) (F : Y → X → Prop) : Prop where
  horizontal : ∀ y, mass L u (F y) ≤ h
  vertical : mass M v (Meets F) ≤ k
  value : val M (fun y => v y * mass L u (F y)) = h*k

variable {L : List X} {M : List Y} {u : X → Nat} {v : Y → Nat}
    {h k : Nat} {F : Y → X → Prop} {y : Y}

theorem absent (a : ¬Meets F y) : mass L u (F y) = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have p : ¬F y x := fun z => a ⟨x,z⟩
    simp [mass,bit,p] at ih ⊢
    exact ih

theorem fullSlice (p : Full L M u v h k F) (z : y ∈ M)
    (pos : 0 < v y) (seen : Meets F y) : mass L u (F y) = h := by
  have q : ∀ j, v j * mass L u (F j) ≤ h * (v j * bit (Meets F j)) := by
    intro j
    by_cases a : Meets F j
    · simp [bit,a,Nat.mul_comm h (v j)]
      exact Nat.mul_le_mul_left (v j) (p.horizontal j)
    · simp [bit,a,absent a]
  have d := Nat.mul_le_mul_left h p.vertical
  have b : val M (fun j => h * (v j * bit (Meets F j))) ≤
      val M (fun j => v j * mass L u (F j)) := by
    rw [scaleVal,p.value]
    exact d
  have t := valEq q b y z
  simp [bit,seen,Nat.mul_comm h (v y)] at t
  exact Nat.eq_of_mul_eq_mul_left pos t

def slices (y : Y) (B : List (Y → X → Prop)) : List (X → Prop) :=
   (B.filter (fun t => decide (Meets t y))).map (fun t => t y)

theorem sliceHits (B : List (Y → X → Prop)) (y : Y) (x : X) :
    hits (slices y B) x = hits (B.map (fun t => t y)) x := by
  induction B with
  | nil => rfl
  | cons t B ih =>
    by_cases a : Meets t y
    · simp [slices,hits,a] at *
      exact ih
    · have no : ¬t y x := fun q => a ⟨x,q⟩
      simp [slices,hits,a,no,bit] at *
      exact ih

theorem sliceRow {B : List (Y → X → Prop)} {S : Y → X → Prop} {r : Nat}
    (cont : ∀ t ∈ B, ∀ j x, t j x → S j x)
    (cov : ∀ j x, S j x → r ≤ hits (B.map (fun t => t j)) x)
    (eq : ∀ j x, S j x → 0 < v j → 0 < u x → hits (B.map (fun t => t j)) x = r)
    (cap : ∀ t ∈ B, Full L M u v h k t)
    (z : y ∈ M) (pos : 0 < v y) : Row L u (S y) (slices y B) r h := by
  constructor
  · intro b g
    obtain ⟨t,a,rfl⟩ := List.mem_map.mp g
    exact cont _ (List.mem_filter.mp a).1 y
  · intro x a
    rw [sliceHits]
    exact cov _ _ a
  · intro x a d
    rw [sliceHits]
    exact eq _ _ a pos d
  · intro b g
    obtain ⟨t,a,rfl⟩ := List.mem_map.mp g
    obtain ⟨j,l⟩ := List.mem_filter.mp a
    exact fullSlice (cap t j) z pos (of_decide_eq_true l)

end
end Catalytic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Catalytic.valMono
#print axioms Spectrum.History.Counter.Catalytic.valEq
#print axioms Spectrum.History.Counter.Catalytic.scaleVal
#print axioms Spectrum.History.Counter.Catalytic.absent
#print axioms Spectrum.History.Counter.Catalytic.fullSlice
#print axioms Spectrum.History.Counter.Catalytic.sliceHits
#print axioms Spectrum.History.Counter.Catalytic.sliceRow
