import Std

namespace Compact
variable {I H C : Type}

-- A nontrivial product contact cannot use only decreasing local relations.
theorem pick (l : List I) (a b : I → Nat) (same good : I → Prop)
    (ident : ∀ i, same i → a i = b i)
    (down : ∀ i, ¬ same i → ¬ good i → b i < a i)
    (diff : ∃ i ∈ l, ¬ same i)
    (le : (l.map a).sum ≤ (l.map b).sum) :
    ∃ i ∈ l, ¬ same i ∧ good i := by
  apply Classical.byContradiction
  intro h
  have bound : ∀ i ∈ l, b i ≤ a i := by
    intro i hi
    by_cases g : same i
    · rw [ident i g]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (down i g (fun z => h ⟨i,hi,g,z⟩))
  have all : ∀ t : List I, t ⊆ l → (t.map b).sum ≤ (t.map a).sum := by
    intro t
    induction t with
    | nil => simp
    | cons v t ih =>
      intro s
      simpa using Nat.add_le_add (bound v (s List.mem_cons_self))
        (ih (fun _ k => s (List.mem_cons_of_mem _ k)))
  have strict : ∀ t : List I, t ⊆ l → (∃ i ∈ t, ¬ same i) →
      (t.map b).sum < (t.map a).sum := by
    intro t
    induction t with
    | nil => simp
    | cons v t ih =>
      rintro s ⟨i,hi,d⟩
      have z : t ⊆ l := fun _ k => s (List.mem_cons_of_mem _ k)
      rcases List.mem_cons.mp hi with he | ht
      · subst v
        have lt := down i d (fun g => h ⟨i,s List.mem_cons_self,d,g⟩)
        simpa using Nat.add_lt_add_of_lt_of_le lt (all t z)
      · simpa using Nat.add_lt_add_of_le_of_lt (bound v (s List.mem_cons_self))
          (ih z ⟨i,ht,d⟩)
  exact (Nat.not_lt_of_le le) (strict l (fun _ h => h) diff)

structure Branch (H C : Type) where
  u : H → C
  v : H → C
  w : H → C
  t : H → C

def Compatible (d : Branch H C) (x y : H) : Prop :=
  d.u x = d.v y ∧ d.w x = d.u y ∧ d.w x = d.t y

theorem idle (z : H → C) (x y : H) (eq : z x = z y) :
    Compatible ⟨z,z,z,z⟩ x y := ⟨eq,eq,eq⟩

def joint (d : I → Branch H C) : Branch (I → H) (I → C) :=
  ⟨fun x i => (d i).u (x i), fun x i => (d i).v (x i),
   fun x i => (d i).w (x i), fun x i => (d i).t (x i)⟩

theorem compatible_joint (d : I → Branch H C) (x y : I → H)
    (ok : ∀ i, Compatible (d i) (x i) (y i)) :
    Compatible (joint d) x y := by
  exact ⟨funext (fun i => (ok i).1),funext (fun i => (ok i).2.1),
         funext (fun i => (ok i).2.2)⟩

theorem split_joint (d : I → Branch H C) (j : I)
    (split : ∀ x y, (d j).v x ≠ (d j).t y) (x y : I → H) :
    (joint d).v x ≠ (joint d).t y := by
  intro eq
  exact split _ _ (congrFun eq j)

#print axioms pick
#print axioms idle
#print axioms compatible_joint
#print axioms split_joint
end Compact
