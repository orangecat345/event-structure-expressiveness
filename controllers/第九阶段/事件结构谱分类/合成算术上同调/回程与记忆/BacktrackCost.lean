import Std
namespace Spectrum.History.Counter

namespace Backtrack

variable {X Y Q A O : Type}

/-- Y is an external task with partial labelled moves and observed answer.
    Evaluate a memory by a closed simulation, using at most w codes per cut.
    A width cap is encoded by absence of w+1 pairwise distinct codes. -/
def Cap (R : Y → Q → Prop) (w : Nat) : Prop :=
  ∀ y (f : Fin (w+1) → Q), (∀ i, R y (f i)) → ∃ i j, i ≠ j ∧ f i = f j

theorem cap_down {S R : Y → Q → Prop} {w : Nat}
    (h : Cap R w) (sub : ∀ y q, S y q → R y q) : Cap S w := by
  intro y f hf
  exact h y f fun i => sub _ _ (hf i)

def Floor (move : Y → A → Y → Prop) (answer : Y → O)
    (w d : Nat) (Q : Type) : Prop :=
  ∀ (book : List Q) (S : Y → Q → Prop) (next : A → Q → Q) (read : Q → O),
    (∀ y, ∃ q, S y q) → (∀ y q, S y q → q ∈ book) →
    (∀ y q, S y q → read q = answer y) →
    (∀ y a z q, move y a z → S y q → S z (next a q)) →
    Cap S w → d ≤ book.length

def Carries (R : X → Y → Q → Prop) (x z : X) (f : Q → Q) : Prop :=
  ∀ y q, R x y q → R z y (f q)

def Image (R : X → Y → Q → Prop) (x : X) (f : Q → Q) : Y → Q → Prop :=
  fun y q => ∃ p, R x y p ∧ f p = q

theorem return_step {R : X → Y → Q → Prop} {x z : X} {f g : Q → Q}
    (go : Carries R x z f) (back : Carries R z x g)
    {y y' : Y} (h : Q → Q) (step : ∀ q, R z y q → R z y' (h q))
    (q : Q) (a : Image R x f y q) : Image R x f y' (f (g (h q))) := by
  obtain ⟨p,b,rfl⟩ := a
  exact ⟨_,back _ _ (step _ (go _ _ b)),rfl⟩

/-- A cut may charge some source codes and some target codes. The
    simulation after each external input runs the return path and the
    forward path. No commutation of the control updates is assumed. -/
theorem weighted_cut {R : X → Y → Q → Prop} {x z : X} {f g : Q → Q}
    {move : Y → A → Y → Prop} {answer : Y → O} {w d : Nat}
    (floor : Floor move answer w d Q)
    (go : Carries R x z f) (back : Carries R z x g)
    (full : ∀ y, ∃ q, R x y q) (budget : Cap (R z) w)
    (next : A → Q → Q) (read : Q → O)
    (step : ∀ y a y' q, move y a y' → R z y q → R z y' (next a q))
    (cost : ∀ y q, R z y q → read q = answer y)
    (left right : List Q)
    (cut : ∀ y q, R x y q → q ∈ left ∨ f q ∈ right) :
    d ≤ left.length + right.length := by
  let book := left.map f ++ right
  let t : A → Q → Q := fun a q => f (g (next a q))
  have sub : ∀ y q, Image R x f y q → R z y q := by
    rintro y _ ⟨q,h,rfl⟩
    exact go _ _ h
  suffices d ≤ book.length by simpa [book] using this
  apply floor book (Image R x f) t read
  · intro y
    obtain ⟨q,h⟩ := full y
    exact ⟨_,q,h,rfl⟩
  · rintro y _ ⟨q,h,rfl⟩
    apply List.mem_append.mpr
    exact (cut _ _ h).imp (fun m => List.mem_map.mpr ⟨q,m,rfl⟩) id
  · exact fun y q h => cost y q (sub _ _ h)
  · exact fun y a y' q m b =>
      return_step go back (next a) (fun r => step y a y' r m) q b
  · exact cap_down budget sub

/-- The target support contains all surviving sources, even if they
    are witnessed in unrelated outside contexts. -/
theorem survivors (R : X → Y → Q → Prop) (legal : X → Prop)
    (next : X → X) (t : Q → Q) (q : Q)
    (step : ∀ x, legal x → Carries R x (next x) t)
    (x : X) (ok : legal x) (present : ∃ y, R x y q) :
    ∃ y, R (next x) y (t q) := by
  obtain ⟨y,h⟩ := present
  exact ⟨y,step x ok _ _ h⟩

/-- Equalities on the regular grid transport in both directions. -/
theorem grid_kernel (R : X → Y → Q → Prop) (act : Y → Y → Q → Q)
    (walk : ∀ i j x q, R x i q → R x j (act i j q))
    (lab : X → Y → Q) (live : ∀ x y, R x y (lab x y))
    (unique : ∀ x y q, R x y q → q = lab x y)
    (x z : X) (i j : Y) :
    lab x i = lab z i ↔ lab x j = lab z j := by
  have dir : ∀ a b, lab x a = lab z a → lab x b = lab z b := by
    intro a b h
    have first := unique x b _ (walk a b x _ (live x a))
    rw [h] at first
    exact first.symm.trans (unique z b _ (walk a b z _ (live z a)))
  exact ⟨dir i j,dir j i⟩

end Backtrack
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Backtrack.cap_down
#print axioms Spectrum.History.Counter.Backtrack.return_step
#print axioms Spectrum.History.Counter.Backtrack.weighted_cut
#print axioms Spectrum.History.Counter.Backtrack.survivors
#print axioms Spectrum.History.Counter.Backtrack.grid_kernel
