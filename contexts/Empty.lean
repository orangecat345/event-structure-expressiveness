import Std
namespace Deferred
variable {X R Q I : Type}

-- The maps after a common background extension factor through both columns.
theorem common (u v w : X → Q) (f g : Q → Q)
    (fu : ∀ x, w x = f (u x)) (gv : ∀ x, w x = g (v x))
    (r b c : X) (ur : u r = u c) (vb : v b = v c) :
    w r = w b := by
  calc
    w r = w c := by rw [fu,fu,ur]
    _ = w b := by rw [gv,gv,vb]

-- If the bit is determined for all continuations, there is no false negative.
theorem test (y : R → Q) (probe : Q → Bool) (x : Bool)
    (fixed : ∀ r, probe (y r) = x) :
    ∀ r t, probe (y r) = probe (y t) := by
  intro r t
  rw [fixed,fixed]

-- At equality an empty code separates the whole six-role cube.  The
-- chosen continuation may depend on both the test and its value.
structure History (I : Type) where
  d : I → Bool
  v : I → Bool
  j : I → Bool
  no : ∀ i, d i = true → j i = false

theorem recover (s : History I → Q) (step : R → Q → Q)
    (y : Q → I → Bool) (read : Q → (I → Bool) → I → Bool)
    (known : ∀ x i, read (s x) x.d i = x.v i)
    (testable : ∀ x i, x.d i = true ↔
        ∀ r t, y (step r (s x)) i = y (step t (s x)) i)
    (pick : (I → Bool) → (I → Bool) → R)
    (base : (I → Bool) → (I → Bool) → I → Bool)
    (predict : ∀ x i, x.j i =
        (base x.d x.v i != y (step (pick x.d x.v) (s x)) i))
    (x z : History I) (eq : s x = s z) : x = z := by
  have d : x.d = z.d := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [testable,testable,eq]
  have v : x.v = z.v := by
    funext i
    rw [← known x,← known z,d,eq]
  have j : x.j = z.j := by
    funext i
    rw [predict x,predict z,d,v,eq]
  cases x
  cases z
  simp_all

-- A directed contact on one fixed history cannot occur in both directions.
theorem asymmetric (col : I → X → Q) (i j : I) (x y z : X)
    (nochain : ∀ a b c, col i a = col j b → col i b ≠ col j c)
    (forward : col i x = col j y) (backward : col j x = col i z) : False :=
  nochain z x y backward.symm forward

-- The volume inequality for seven states in each of k rows on 2k codes.
theorem count (k : Nat) (small : 1 ≤ k) (double : 36*k ≤ 7*k*(k-1))
    (even : 2 ∣ k) : 8 ≤ k := by
  apply Classical.byContradiction
  intro low
  have a : k = 2 ∨ k = 4 ∨ k = 6 := by omega
  rcases a with h|h|h <;> subst k <;> simp at double

#print axioms common
#print axioms test
#print axioms recover
#print axioms asymmetric
#print axioms count
end Deferred
