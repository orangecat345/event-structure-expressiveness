import Std
namespace Pool

variable {I T Q : Type}

-- The absent trigger can be left out of the last common suffix.
theorem completion (x : I → Bool) (j : I) (hit : x j = true)
    (i : I) (missing : x i = false) : i ≠ j := by
  intro same
  subst i
  rw [hit] at missing
  contradiction

-- Any opposite set with a unique differing bit has identical visible flags.
theorem hidden (x y : I → Bool) (S : I → Prop) (k : I)
    (unique : ∀ i, S i → x i ≠ y i → i=k)
    (i : I) (mem : S i) (visible : i ≠ k) : x i = y i :=
  Classical.byContradiction fun no => visible (unique i mem no)

def foldBits (x : I → Bool) (l : List I) :=
  l.foldr (fun i b => Bool.xor (x i) b) false

theorem isolate (x : I → Bool) (k : I) (rest : List I) :
    Bool.xor (foldBits x (k::rest)) (foldBits x rest) = x k := by
  change Bool.xor (Bool.xor (x k) (foldBits x rest)) (foldBits x rest) = x k
  cases x k <;> cases foldBits x rest <;> decide

-- Either the trigger occurs second and recomputes the sum, or a later
-- right signal recomputes it. Steps outside this set preserve its truth.
inductive Move where | fire | right | quiet

def state (old : Bool) (sum : Bool) : Move → Bool
  | .fire | .right => sum
  | .quiet => old

theorem maintain (old past now : Bool) (m : Move) (fired : Prop)
    (ok : fired → old=past) (same : m=.quiet → past=now)
    (after : fired ∨ m=.fire) : state old now m = now := by
  cases m with
  | fire => rfl
  | right => rfl
  | quiet =>
    rcases after with h|h
    · exact (ok h).trans (same rfl)
    · contradiction

-- A post-collision suffix can be added after the four corners meet.
theorem append (next : Q → Q) (a b c d : Q)
    (ab : a=b) (cd : c=d) (ac : a=c) (probe : next b ≠ next d) : False := by
  exact probe (congrArg next (ab.symm.trans (ac.trans cd)))

-- Explicit two-sided construction with one pool for each left index.
theorem explicit (D : I → I → Prop) (pick : ∀ i, ∃ j, D i j)
    (E : (I → I) → I → Prop) (nonempty : ∀ a, ∃ k, E a k)
    (S : I → I → Prop) (unique : ∀ Y : I → Prop, (∃ k, Y k) →
      ∃ i k, S i k ∧ Y k ∧ ∀ l, S i l → Y l → l=k) :
    ∃ a : I → I, ∃ i k, D i (a i) ∧ S i k ∧ E a k ∧
      ∀ l, S i l → E a l → l=k := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice pick
  obtain ⟨i,k,mem,yes,one⟩ := unique (E a) (nonempty a)
  exact ⟨a,i,k,h i,mem,yes,one⟩

-- One trigger per directed edge implies that one vertex must be able to
-- trigger every coordinate. This uses only single-coordinate differences.
theorem all_triggers (edge : T → T → I → Prop)
    (force : ∀ f : T → I, ∃ t u, edge t u (f t)) :
    ∃ t, ∀ i, ∃ u, edge t u i := by
  apply Classical.byContradiction
  intro no
  have absent : ∀ t, ∃ i, ¬ ∃ u, edge t u i := by
    intro t
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨t,?_⟩
    intro i
    exact Classical.byContradiction fun neg => h ⟨i,neg⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice absent
  obtain ⟨t,u,h⟩ := force f
  exact hf t ⟨u,h⟩

#print axioms completion
#print axioms hidden
#print axioms isolate
#print axioms maintain
#print axioms append
#print axioms explicit
#print axioms all_triggers
end Pool
