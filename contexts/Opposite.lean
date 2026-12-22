import Std
namespace Opposite
variable {T U I C : Type}

-- The macro graph forces a common column label. An edge in its blow-up
-- can then match the two bit positions independently.
theorem lift (base : T → T → C → Prop)
    (hit : ∀ f : T → C, ∃ t s, base t s (f t) ∧ f t = f s)
    (label : T → U → C) (coord : T → U → I)
    (large : (U → Prop) → Prop)
    (pigeon : ∀ t, ∃ c, large (fun x => label t x = c))
    (edge : U → U → I → I → Prop)
    (pairs : ∀ P Q : U → Prop, large P → large Q → ∀ f g : U → I,
       ∃ x y, P x ∧ Q y ∧ edge x y (f x) (g y)) :
    ∃ t s x y, base t s (label t x) ∧ label t x = label s y ∧
       edge x y (coord t x) (coord s y) := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice pigeon
  obtain ⟨t,s,b,h⟩ := hit a
  obtain ⟨x,y,hx,hy,k⟩ := pairs _ _ (ha t) (ha s) (coord t) (coord s)
  exact ⟨t,s,x,y,hx.symm ▸ b,hx.trans (h.trans hy.symm),k⟩

-- A small deterministic complete bipartite example with the function
-- space as its right side.
theorem rows (f : I → I) (g : (I → I) → I) :
    ∃ i : I, ∃ a : I → I, f i = a i ∧ g a = i :=
  ⟨g f,f,rfl,rfl⟩

-- The queried coordinate at the opposite endpoint need not be the bit
-- enabling the probe here.
theorem recover (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> decide

theorem read (x y : I → Bool) (k : I) :
    (Bool.xor (x k) (Bool.xor (x k) (y k)) = false) ↔ y k = false := by
  rw [recover]

#print axioms lift
#print axioms rows
#print axioms recover
#print axioms read
end Opposite
