import Std
/-!
Finite products at the penultimate width. A shell records the price of
a proper subset size after clearing a common denominator. Conditions on
the binomial coefficients are checked separately for all sizes in the text.
-/
namespace OneCorner

def forkPrice (q : Nat) : Nat := 2*q*4^(q-1)

theorem threeExamples : forkPrice 2 = 16 ∧ forkPrice 3 = 96 ∧
    forkPrice 4 = 512 ∧ forkPrice 5 = 2560 := by decide

theorem plateCount (q : Nat) :
    q * (2 * 4^(q-1)) = forkPrice q := by
  simp [forkPrice, ← Nat.mul_assoc, Nat.mul_comm q 2]

/-- For t<q the original 2^t choices have at most q-t extra planes.
This is an upper bound even when the main code has disappeared. -/
theorem peak {q t : Nat} (h : 2 ≤ q) (lt : t < q) :
    2^t+(q-t) ≤ 2^q-1 := by
  induction q generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases m : n = 1
    · subst n
      have : t = 0 ∨ t = 1 := by omega
      rcases this with e|e <;> subst t <;> decide
    have ge : 2 ≤ n := by omega
    have p : 2 ≤ 2^n := by
      cases n with
      | zero => omega
      | succ j =>
        have : 0 < 2^j := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]
        omega
    by_cases e : t = n
    · subst t
      rw [Nat.pow_succ]
      omega
    have z := ih ge (by omega : t < n)
    rw [Nat.pow_succ]
    omega

/-- The witnesses for two selected planes cannot coincide, since then
the code would contain the origin and vary in every coordinate. -/
def Hit {ι Q : Type} (R : (ι → Bool) → Q → Prop) : Prop :=
  ∀ c, R (fun _ => false) c →
  (∀ j, ∃ u, R u c ∧ u j = true) → False

def Plane {ι Q : Type} (R : (ι → Bool) → Q → Prop)
    (i : ι) (b : Bool) (c : Q) : Prop :=
  ∀ u, u i = b → R u c

theorem planesDiffer {ι Q : Type} {R : (ι → Bool) → Q → Prop}
    (ban : Hit R) {i j : ι} (diff : i ≠ j)
    {a b : Q} (pa : Plane R i false a) (pb : Plane R j false b) : a ≠ b := by
  classical
  rintro rfl
  apply ban a (pa _ rfl)
  intro k
  let u := fun m => decide (m = k)
  by_cases e : i = k
  · have h : j ≠ k := fun p => diff (e.trans p.symm)
    exact ⟨u,pb u (by simp [u,h]),by simp [u]⟩
  · exact ⟨u,pa u (by simp [u,e]),by simp [u]⟩

theorem planeAndMain {ι Q : Type} {R : (ι → Bool) → Q → Prop}
    (ban : Hit R) {i j : ι} {a b : Q}
    (pa : Plane R i false a) (pb : Plane R j true b) : a ≠ b := by
  rintro rfl
  exact ban a (pa _ rfl) (fun _ => ⟨fun _ => true,pb _ rfl,rfl⟩)

theorem oneLayer {p τ parent miss nt : Nat}
    (bill : nt ≤ p+25*parent+τ)
    (terminal : miss ≤ 2*nt)
    (holes : τ ≤ 10*parent) :
    miss ≤ 2*p + 70*parent := by omega

theorem pointLayer {p τ parent miss nt : Nat}
    (bill : nt ≤ p+25*parent+τ)
    (terminal : miss ≤ 3*nt)
    (holes : τ ≤ 10*parent) :
    miss ≤ 3*(p + 35*parent) := by omega

theorem potential {previous price missing bound : Nat}
    (old : 200*previous ≤ 4*bound)
    (fresh : 30*price ≤ 19*bound)
    (step : missing ≤ 3*(price+35*previous)) :
    missing ≤ 4*bound := by omega

/-- The induction goes from the top proper layer down to the empty one.
Budgets include multiplicities and a common denominator. Each additional
layer may cost 70 times the previous coefficient. -/
inductive Compensated : Nat → Nat → Nat → Prop where
  | nil (a : Nat) : Compensated a 0 0
  | next {a d d' p pay rest : Nat}
      (cut : d ≤ 2*p+70*d')
      (weight : 2*a*p ≤ pay)
      (deeper : Compensated (a*70) d' rest) :
      Compensated a d (pay+rest)

theorem compensation {a d total : Nat} (c : Compensated a d total) :
    a*d ≤ total := by
  induction c with
  | nil a => simp
  | @next a d d' p pay rest cut weight deeper ih =>
    have h := Nat.mul_le_mul_left a cut
    rw [Nat.left_distrib, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a 2] at h
    exact Nat.le_trans h (Nat.add_le_add weight ih)

theorem price {M base target mul proper top q lost : Nat}
    (pos : 0 < mul)
    (decompose : base*mul+proper+top ≤ M*mul)
    (main : target*mul ≤ top+(4*q+10)*lost)
    (checks : Compensated (4*q+10) lost proper) :
    base+target ≤ M := by
  have h := compensation checks
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul]
  omega

theorem exact {M q mul proper top lost : Nat}
    (positive : 0 < mul)
    (sectors : 50^q*mul+proper+top ≤ M*mul)
    (main : forkPrice q*mul ≤ top+(4*q+10)*lost)
    (checks : Compensated (4*q+10) lost proper)
    (upper : M ≤ 50^q+forkPrice q) :
    M = 50^q+forkPrice q := by
  exact Nat.le_antisymm upper (price positive sectors main checks)

#print axioms OneCorner.plateCount
#print axioms OneCorner.peak
#print axioms OneCorner.planesDiffer
#print axioms OneCorner.planeAndMain
#print axioms OneCorner.oneLayer
#print axioms OneCorner.pointLayer
#print axioms OneCorner.potential
#print axioms OneCorner.compensation
#print axioms OneCorner.exact
end OneCorner
