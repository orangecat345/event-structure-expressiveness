import Std

namespace Static
variable {A C : Type}

-- Each edge forbids its own label at both ends.
def Forces (E : A → A → C → Prop) : Prop :=
  ∀ f : A → C, ∃ u v, E u v (f u) ∧ f u = f v

structure Simple (E : A → A → C → Prop) : Prop where
  flip : ∀ u v c, E u v c → E v u c
  loop : ∀ u c, ¬ E u u c
  unique : ∀ u v c d, E u v c → E u v d → c=d
  triangle : ∀ u v w c d e, E u v c → E v w d → E w u e → False

def first (x y : Bool) (_ : Unit) := x ≠ y

theorem start : Forces first ∧ Simple first := by
  constructor
  · intro f
    exact ⟨true,false,by unfold first; decide,Subsingleton.elim _ _⟩
  constructor
  · exact fun _ _ _ e => Ne.symm e
  · exact fun _ _ h => h rfl
  · exact fun _ _ _ _ _ _ => rfl
  · intro u v w c d e
    unfold first
    cases u <;> cases v <;> cases w <;> simp

abbrev Vertex (A : Type) := Sum (A × A) ((A → A) × A)

-- In the left part, indices name old copies. On the right a copy is
-- indexed by a whole selection of one vertex from each left copy.
def edge (E : A → A → C → Prop) : Vertex A → Vertex A → Option C → Prop
  | .inl (i,x), .inl (j,y), some c => i=j ∧ E x y c
  | .inr (u,x), .inr (v,y), some c => u=v ∧ E x y c
  | .inl (i,x), .inr (v,y), none => i=y ∧ x=v i
  | .inr (v,y), .inl (i,x), none => i=y ∧ x=v i
  | _,_,_ => False

theorem simple (E : A → A → C → Prop) (h : Simple E) : Simple (edge E) := by
  obtain ⟨rev,loop,uniq,tri⟩ := h
  constructor
  · rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) (_|c) <;> simp [edge] <;> grind
  · rintro (⟨i,x⟩|⟨i,x⟩) (_|c) <;> simp [edge,loop]
  · rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) (_|c) (_|d) <;> simp [edge] <;> grind
  · rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) (⟨k,z⟩|⟨k,z⟩) (_|c) (_|d) (_|e) <;>
      simp [edge] <;> grind

theorem hit [Inhabited C] (E : A → A → C → Prop) (force : Forces E)
    (f : A → Option C)
    (avoid : ∀ u v c, E u v c → f u = some c → f v = some c → False) :
    ∃ u, f u = none := by
  apply Classical.byContradiction
  intro absent
  let g := fun u => (f u).getD default
  have yes : ∀ u, f u = some (g u) := by
    intro u
    unfold g
    cases eq : f u with
    | none => exact False.elim (absent ⟨u,eq⟩)
    | some c => rfl
  obtain ⟨u,v,b,s⟩ := force g
  exact avoid u v _ b (yes u) (by rw [s]; exact yes v)

theorem extend [Inhabited C] (E : A → A → C → Prop) (force : Forces E) :
    Forces (edge E) := by
  intro f
  apply Classical.byContradiction
  intro no
  have avoid : ∀ x y c, edge E x y c → f x = c → f y = c → False := by
    intro x y c e a b
    exact no ⟨x,y,a.symm ▸ e,a.trans b.symm⟩
  have left : ∀ i, ∃ x, f (.inl (i,x)) = none := by
    intro i
    exact hit E force (fun x => f (.inl (i,x)))
      (fun u v c e => avoid (.inl (i,u)) (.inl (i,v)) (some c) ⟨rfl,e⟩)
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice left
  obtain ⟨y,hy⟩ := hit E force (fun x => f (.inr (u,x)))
    (fun s t c e => avoid (.inr (u,s)) (.inr (u,t)) (some c) ⟨rfl,e⟩)
  exact avoid (.inl (y,u y)) (.inr (u,y)) none ⟨rfl,rfl⟩ (hu y) hy

theorem clean_layer (E : A → A → C → Prop) (force : Forces E)
    (bad : A → C → Prop)
    (separated : ∀ u v c, E u v c → bad u c → bad v c → False) :
    ∃ u, ∀ c, ¬bad u c := by
  apply Classical.byContradiction
  intro no
  have allBad : ∀ u, ∃ c, bad u c := by
    intro u
    exact Classical.byContradiction (fun h => no ⟨u,fun c k => h ⟨c,k⟩⟩)
  obtain ⟨f,h⟩ := Classical.axiomOfChoice allBad
  obtain ⟨u,v,e,s⟩ := force f
  exact separated u v _ e (h u) (by rw [s]; exact h v)

#print axioms start
#print axioms simple
#print axioms hit
#print axioms extend
#print axioms clean_layer
end Static
