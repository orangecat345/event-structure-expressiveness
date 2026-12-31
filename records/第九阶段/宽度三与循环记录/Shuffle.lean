import Std
/-!
Internal records under shuffling. Word actions below are functions on
codes. Each commutation hypothesis is used only on a legal prefix.
The anchor, the path-rank bounds and the actual cuts are supplied by
the proofs in the accompanying notes.
-/
namespace ShuffleRecord
variable {Q A B : Type}

/-- A fixed history in a disjoint group is cancellable at a recurrent anchor. -/
theorem cancel (s : Q) (u v h k : Q → Q)
    (back : k (h s) = s)
    (ru : k (h (u s)) = u (k (h s)))
    (rv : k (h (v s)) = v (k (h s)))
    (joint : h (u s) = h (v s)) : u s = v s := by
  calc
    u s = k (h (u s)) := by rw [ru, back]
    _ = k (h (v s)) := congrArg k joint
    _ = v s := by rw [rv, back]

/-- Different external histories meet at the same physical point.
A common return followed by a chosen inverse closes one side. -/
theorem loopOfMerge (s : Q) (u v h j k : Q → Q)
    (back : k (j s) = s)
    (ru : k (h (u s)) = u (k (h s)))
    (rv : k (j (v s)) = v (k (j s)))
    (joint : h (u s) = j (v s)) (diff : u s ≠ v s) :
    u (k (h s)) = v s ∧ k (h s) ≠ s := by
  have e := congrArg k joint
  rw [ru,rv,back] at e
  exact ⟨e,fun t => diff ((congrArg u t.symm).trans e)⟩

/-- The local pair can never be merged by another local continuation.
d is a local inverse for the entire continued prefix, at s. -/
theorem survives (s : Q) (u v t b d : Q → Q)
    (loop : u (t s) = v s) (moves : t s ≠ s)
    (back : d (b (u s)) = s)
    (cross : d (b (u (t s))) = t (d (b (u s)))) :
    b (u s) ≠ b (v s) := by
  intro e
  rw [loop,← e,back] at cross
  exact moves cross.symm

theorem separate {m inside outside ca : Nat}
    (small : m < 2*(inside*outside))
    (charge : ca*outside ≤ m) :
    ¬ (2*inside ≤ ca) := by
  intro h
  apply Nat.not_le_of_lt small
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) charge

/-- The product of the choices of histories, modulo the code of each
group, injects into the fibre of the joint physical point. -/
theorem product {ι : Type} {F : ι → Type}
    (combine : ((i : ι) → F i) → Q)
    (apart : ∀ u v i, u i ≠ v i → combine u ≠ combine v) :
    ∀ u v, combine u = combine v → u = v := by
  intro u v e
  funext i
  exact Classical.byContradiction (fun h => apart u v i h e)

/-- A missing direction and all its completed faces force distinct
outcomes for different choices of the last module, at fixed local words. -/
theorem differentLast {ι : Type} (claims : Q → ι → Prop) (last : ι → Q)
    (absent : ∀ c, (∀ i, claims c i) → False)
    (keep : ∀ i j, j ≠ i → claims (last i) j) :
    ∀ i j, last i = last j → i = j := by
  intro i j e
  apply Classical.byContradiction
  intro ne
  apply absent (last i)
  intro k
  by_cases h : k = i
  · subst k
    rw [e]
    exact keep j i ne
  · exact keep i k h

theorem onlyLast {ι : Type} (claims : Q → ι → Prop) (last : ι → Q)
    (absent : ∀ c, (∀ i, claims c i) → False)
    (keep : ∀ i j, j ≠ i → claims (last i) j) :
    ∀ i j, claims (last i) j ↔ j ≠ i := by
  intro i j
  refine ⟨?_, keep i j⟩
  intro h eq
  subst j
  apply absent (last i)
  intro k
  by_cases e : k = i
  · exact e.symm ▸ h
  · exact keep i k e

/-- One-site discrepancy invariant of the reference-label construction. -/
def AtMostOne {ι : Type} (u v : ι → A) : Prop :=
  ∀ i j, u i ≠ v i → u j ≠ v j → i = j

theorem next {ι : Type} {u v u' v' : ι → A} (a : ι)
    (inv : AtMostOne u v)
    (fixed : ∀ i, i ≠ a → u' i = u i ∧ v' i = v i)
    (create : u' a ≠ v' a → ∀ i, i ≠ a → u i = v i) :
    AtMostOne u' v' := by
  intro i j di dj
  by_cases x : i = a
  · subst i
    apply Classical.byContradiction
    intro h
    exact dj ((fixed _ (Ne.symm h)).1.trans
      ((create di _ (Ne.symm h)).trans (fixed _ (Ne.symm h)).2.symm))
  by_cases y : j = a
  · subst j
    exact False.elim (di ((fixed _ x).1.trans ((create dj _ x).trans (fixed _ x).2.symm)))
  apply inv i j
  · rw [← (fixed i x).1, ← (fixed i x).2]
    exact di
  · rw [← (fixed j y).1, ← (fixed j y).2]
    exact dj

theorem sameWordUpper {q t d r : Nat} (sum : t+d+r = q) :
    t+d+(if r>0 then 1 else 0) ≤ q := by split <;> omega

theorem threshold : 52^17 < 2*50^17 ∧ 2*50^18 < 52^18 ∧
    130832 < 2^17 ∧ 2^17 < 52^2*50 ∧ 52*50^2 < 2^17 := by decide

theorem restrictedBitBudget {m : Nat} (fits : m ≤ 2^17)
    (commutes : Prop) (bill : commutes → 52^2*50 ≤ m) : ¬ commutes := by
  intro h
  have hm := bill h
  omega

#print axioms cancel
#print axioms loopOfMerge
#print axioms survives
#print axioms separate
#print axioms product
#print axioms differentLast
#print axioms onlyLast
#print axioms next
#print axioms sameWordUpper
#print axioms threshold
#print axioms restrictedBitBudget
end ShuffleRecord
