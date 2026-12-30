import Std
namespace Spectrum.History.Counter

namespace Phase
set_option maxHeartbeats 500000
variable {G : Type} [Add G] [Std.Associative (· + · : G → G → G)]
    [Std.Commutative (· + · : G → G → G)]

def Cancel (G : Type) [Add G] := ∀ x y z : G, x + y = x + z → y = z

/-- Identity perfect matching. All four returns and no returns acquire
    the same code, so the blocked mask could not be decoded. -/
theorem identity_impossible (can : Cancel G) (a b c d z : G)
    (zero : ∀ x : G, x + z = x)
    (m : a+b+c=d) (u : b+c=d+a) (v : a+c=d+b) (w : a+b=d+c) :
    a+b+c+d=z := by
  have ha : a+a=z := can (b+c) _ _ (by
    calc
      b+c+(a+a) = a+b+c+a := by ac_rfl
      _ = b+c+z := by rw [m,← u,zero])
  have hb : b+b=z := can (a+c) _ _ (by
    calc
      a+c+(b+b) = a+b+c+b := by ac_rfl
      _ = a+c+z := by rw [m,← v,zero])
  have hc : c+c=z := can (a+b) _ _ (by
    calc
      a+b+(c+c) = a+b+c+c := by ac_rfl
      _ = a+b+z := by rw [m,← w,zero])
  calc
    a+b+c+d = a+b+c+(a+b+c) := by rw [m]
    _ = a+a+(b+b)+(c+c) := by ac_rfl
    _ = z := by rw [ha,hb,hc,zero,zero]

/-- After renaming, any non-identity perfect matching swaps the centre
    with c. Its two diagonal equalities force both doubles to equal c. -/
theorem swapped (can : Cancel G) (a b c d : G)
    (m : a+b=d) (u : b+c=d+a) (v : a+c=d+b) :
    a+a=c ∧ b+b=c := by
  constructor
  · apply can b
    calc
      b+(a+a) = a+b+a := by ac_rfl
      _ = b+c := by rw [m,u]
  · apply can a
    calc
      a+(b+b) = a+b+b := by ac_rfl
      _ = a+c := by rw [m,v]

theorem doubling_fails (can : Cancel G) (a b c d : G)
    (ne : a ≠ b) (m : a+b=d) (u : b+c=d+a) (v : a+c=d+b) :
    ¬ (∀ x y : G, x+x=y+y → x=y) := by
  intro h
  obtain ⟨s,t⟩ := swapped can a b c d m u v
  exact ne (h _ _ (s.trans t.symm))

/-- The three union sizes dominate two copies plus their joint translate.
    Check one element, with Booleans recording membership. -/
theorem union_point (s a b c : Bool) :
    (s || a).toNat + (s || b).toNat + (s || c).toNat ≥
    2*s.toNat + (a || b || c).toNat := by
  cases s <;> cases a <;> cases b <;> cases c <;> decide

/-- Replacing one factor at a time on the original function only requires
    positive left factors and commutation. No cardinality inequality on
    already transformed functions is postulated. -/
def run {X : Type} (fs : List (X → X)) (v : X) := fs.foldr (fun f x => f x) v

variable {X : Type}

theorem apply_le {R : X → X → Prop} (fs : List (X → X)) {v w : X}
    (p : ∀ f ∈ fs, ∀ a b, R a b → R (f a) (f b)) (h : R v w) :
    R (run fs v) (run fs w) := by
  induction fs with
  | nil => exact h
  | cons f t ih => exact p f (by simp) _ _ (ih (fun g hg => p g (by simp [hg])))

theorem commute_run (f : X → X) (fs : List (X → X)) (v : X)
    (p : ∀ g ∈ fs, ∀ x, f (g x)=g (f x)) :
    f (run fs v) = run fs (f v) := by
  induction fs with
  | nil => rfl
  | cons g t ih =>
    change f (g (run t v)) = g (run t (f v))
    rw [p g (by simp), ih (fun h hh => p h (by simp [hh]))]

variable {I : Type}
theorem replace (R : X → X → Prop)
    (refl : ∀ a, R a a) (tr : ∀ a b c, R a b → R b c → R a c)
    (f g : I → X → X) (s : List I) (v : X)
    (mf : ∀ i a b, R a b → R (f i a) (f i b))
    (mg : ∀ i a b, R a b → R (g i a) (g i b))
    (cf : ∀ i j x, f i (f j x)=f j (f i x))
    (cg : ∀ i j x, g i (f j x)=f j (g i x))
    (unit : ∀ i, R (g i v) (f i v)) :
    R (run (s.map g) v) (run (s.map f) v) := by
  induction s with
  | nil => exact refl v
  | cons i t ih =>
    change R (g i (run (t.map g) v)) (f i (run (t.map f) v))
    apply tr _ _ _ (mg i _ _ ih)
    have h₁ : g i (run (t.map f) v)=run (t.map f) (g i v) := by
      apply commute_run
      intro u hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact cg i j
    have h₂ : f i (run (t.map f) v)=run (t.map f) (f i v) := by
      apply commute_run
      intro u hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact cf i j
    rw [h₁,h₂]
    apply apply_le _ _ (unit i)
    intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact mf j
end Phase
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Phase.identity_impossible
#print axioms Spectrum.History.Counter.Phase.swapped
#print axioms Spectrum.History.Counter.Phase.doubling_fails
#print axioms Spectrum.History.Counter.Phase.union_point
#print axioms Spectrum.History.Counter.Phase.apply_le
#print axioms Spectrum.History.Counter.Phase.commute_run
#print axioms Spectrum.History.Counter.Phase.replace
