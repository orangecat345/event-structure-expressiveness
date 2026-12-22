import Std

namespace CollisionCube
variable {Q : Type}

/-- The late input has the selector mask set to zero. The first equation
comes from interchanging the selectors and the right signals at an absent
left trigger. The second equality identifies the common opposite corner. -/
theorem corner (a b c d : Q) (right left early late : Q → Q) (test : Q → Bool)
    (equalX : a=b) (equalY : c=d)
    (swap : late (right a) = early a)
    (common : right b = left c)
    (refuse : test (early b) = false)
    (admit : test (late (left d)) = true) : False := by
  rw [←equalX,swap.symm,equalX,common,equalY,admit] at refuse
  contradiction

variable {I U A : Type}

def clash (side : U → I → Bool) (u v : U) (p q : I → Prop) : Prop :=
  (∃ i, p i ∧ q i) ∧ ∀ i, p i ∨ q i → side u i ≠ side v i

def obstruction (side : U → I → Bool) : Prop :=
  ∀ marks : U → I → Prop, (∀ u, ∃ i, marks u i) →
    ∃ u v, clash side u v (marks u) (marks v)

def support (sig : A → I → Q) (a b : A) (i : I) := sig a i ≠ sig b i

/-- Local assumptions on the chosen family of one-sided experiments.
A distinct same-code pair differs in a data position. The four executions
of 'corner' can be assembled whenever two supports clash. -/
theorem orientation {V : Type} (side : U → I → Bool) (sig : A → I → V)
    (z : U → A → Q) (cube : obstruction side)
    (diff : ∀ u a b, z u a = z u b → a ≠ b → ∃ i, support sig a b i)
    (join : ∀ u v a b c d, z u a = z u b → z v c = z v d →
      clash side u v (support sig a b) (support sig c d) → False) :
    ∃ u, ∀ a b, z u a = z u b → a=b := by
  apply Classical.byContradiction
  intro h
  have bad (u : U) : ∃ ab : A × A, z u ab.1 = z u ab.2 ∧ ab.1 ≠ ab.2 := by
    apply Classical.byContradiction
    intro hn
    exact h ⟨u,fun a b ha => Classical.byContradiction fun e => hn ⟨(a,b),ha,e⟩⟩
  let w := fun u => Classical.choose (bad u)
  have e (u : U) : z u (w u).1 = z u (w u).2 ∧ (w u).1 ≠ (w u).2 :=
    Classical.choose_spec (bad u)
  obtain ⟨u,v,c⟩ := cube (fun u => support sig (w u).1 (w u).2)
    (fun u => diff u _ _ (e u).1 (e u).2)
  exact join u v _ _ _ _ (e u).1 (e v).1 c

theorem count (z : U → A → Q) (inputs : List A) (codes : List Q)
    (nd : inputs.Nodup) (out : ∀ u a, z u a ∈ codes)
    (inj : ∃ u, ∀ a b, z u a = z u b → a=b) : inputs.length ≤ codes.length := by
  obtain ⟨u,hu⟩ := inj
  have dis : (inputs.map (z u)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact nd.imp fun ne eq => ne (hu _ _ eq)
  rw [←List.length_map (f:=z u)]
  apply dis.length_le_of_subset
  intro q h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact out u a

#print axioms corner
#print axioms orientation
#print axioms count
end CollisionCube
