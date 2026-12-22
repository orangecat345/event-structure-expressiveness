import Std
namespace Layered
variable {T U V J Q : Type} {k : Nat}

-- Columns in different groups may come from unrelated inner vertices.
structure Label (U V J : Type) where
  u : U
  v : U
  diff : u ≠ v
  x : V
  y : V
  a : J
  b : J

def clash (z : T → U → V → J → Q) (t : T) (l : Label U V J) :=
  z t l.u l.x l.a = z t l.v l.y l.b

theorem outside (z : T → U → V → J → Q)
    (E : T → T → Label U V J → Prop)
    (hit : ∀ f : T → Label U V J, ∃ u v, E u v (f u) ∧ f u = f v)
    (avoid : ∀ t s l, E t s l → clash z t l → clash z s l → False) :
    ∃ t, ∀ l, ¬clash z t l := by
  apply Classical.byContradiction
  intro no
  have every : ∀ t, ∃ l, clash z t l := by
    intro t
    apply Classical.byContradiction
    exact fun h => no ⟨t, fun l x => h ⟨l,x⟩⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice every
  obtain ⟨t,s,h,g⟩ := hit f
  exact avoid t s (f t) h (hf t) (by rw [g]; exact hf s)

-- One fixed outer layer suffices. The inner vertices and k witnesses are
-- allowed to depend on the group.
theorem palette (z : T → U → V → J → Q) (o : Q) (t : T)
    (free : ∀ l, ¬clash z t l) (sep : ∀ u v j, o ≠ z t u v j)
    (enough : ∀ u, ∃ v, ∃ p : Fin k → J,
        ∀ a b, z t u v (p a) = z t u v (p b) → a=b) :
    ∃ f : Option (U × Fin k) → Q, ∀ a b, f a = f b → a=b := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice enough
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice hv
  let f : Option (U × Fin k) → Q := fun w => match w with
    | none => o
    | some (u,a) => z t u (v u) (p u a)
  refine ⟨f,?_⟩
  rintro (_|⟨u,i⟩) (_|⟨w,j⟩) h
  · rfl
  · exact False.elim (sep _ _ _ h)
  · exact False.elim (sep _ _ _ h.symm)
  · by_cases q : u=w
    · subst w
      rw [hp u i j h]
    · exact False.elim (free ⟨u,w,q,v u,v w,p u i,p w j⟩ h)

-- A fresh external gate and its own local gate may precede a common
-- selection without revealing the local gate of the other endpoint.
theorem carry (a b : Q) (gate localGate choice : Q → Q)
    (same : a=b) : choice (localGate (gate a)) = choice (localGate (gate b)) := by
  rw [same]

-- With every required ordinary selection present, the final selection is
-- either the positive control or an ordinary step seeing it, or there is
-- no positive control. All required ordinary positions exclude their rivals.
theorem last (positive isPlus isOrdinary readPlus : Bool)
    (present : positive = true → isPlus = true ∨ (isOrdinary = true ∧ readPlus = true))
    (sound : isPlus = true ∨ (isOrdinary = true ∧ readPlus = true) → positive = true) :
    (isPlus || isOrdinary && readPlus) = positive := by
  cases positive <;> cases isPlus <;> cases isOrdinary <;> cases readPlus <;> simp_all

#print axioms outside
#print axioms palette
#print axioms carry
#print axioms last
end Layered
