import Std

namespace Projection
variable {C H : Type}

-- Two layer collisions force the four corners V,U,W,T into a chain.
theorem rectangle (a b c e : C) (left right : C → C)
    (byE byC byA : C → C) (probe : C → Bool)
    (cornerU : byE (left a) = byA (right e))
    (cornerW : byC (left a) = byA (right c))
    (yes : probe (byE (left b)) = true)
    (no : probe (byC (left b)) = false) : ¬ (a=b ∧ c=e) := by
  rintro ⟨rfl,rfl⟩
  rw [cornerU, ← cornerW, no] at yes
  contradiction

-- A non-empty contact with a smaller or equal first length must have
-- an increasing bit if its membership vectors differ.
theorem increasing {α : Type} (l : List α) (p q : α → Bool)
    (size : l.countP p ≤ l.countP q)
    (change : ∃ a ∈ l, p a ≠ q a) :
    ∃ a ∈ l, p a = false ∧ q a = true := by
  induction l with
  | nil => simp at change
  | cons a l ih =>
    simp only [List.countP_cons] at size
    by_cases h : p a = false ∧ q a = true
    · exact ⟨a,List.mem_cons_self,h⟩
    have rest : l.countP p ≤ l.countP q := by
      cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at size h <;> omega
    by_cases t : ∃ x ∈ l, p x ≠ q x
    · obtain ⟨x,hx,s⟩ := ih rest t
      exact ⟨x,List.mem_cons_of_mem _ hx,s⟩
    have eq : l.countP p = l.countP q := by
      apply List.countP_congr
      intro x hx
      rw [show p x = q x from Classical.byContradiction (fun bad => t ⟨x,hx,bad⟩)]
    obtain ⟨x,hx,hne⟩ := change
    rcases List.mem_cons.mp hx with rfl | hyp
    · cases hp : p x <;> cases hq : q x <;> simp [hp,hq,eq] at hne size h <;> omega
    · exact (t ⟨x,hyp,hne⟩).elim

-- An end vector at one contact orients all contacts, using modulus three.
def tick (n : Fin 3) (x : Bool) := if x then n+1 else n

theorem fixed_direction : ∀ (m n : Fin 3) (a b : Bool),
    tick m false = tick n true → tick m a = tick n b →
    a = false ∧ b = true := by decide

theorem length_order (i j x y : Nat) (h : j ≤ i)
    (eq : i + x = j + y) : x ≤ y := by omega

-- The T branch agrees with U on a successor-closed set.
def top (up : H → Bool) (z : H) : Nat × H :=
  (if up z then 0 else 3,z)
def rightSide (f : H → Option H) (y : H) : Nat × H :=
  match f y with
  | some x => (0,x)
  | none => (1,y)
def leftSide (g : H → Option H) (x : H) : Nat × H :=
  match g x with
  | some y => (0,y)
  | none => (2,x)

theorem extra_edge (up : H → Bool) (f g : H → Option H) (x y : H)
    (fw : g x = some y) (rv : f y = some x) (onset : up y = true) :
    (0,x) = rightSide f y ∧ leftSide g x = (0,y) ∧ leftSide g x = top up y := by
  simp [rightSide,leftSide,fw,rv,top,onset]

theorem separated (up : H → Bool) (f : H → Option H)
    (out : ∀ x y, f y = some x → up x = false) (y z : H) :
    rightSide f y ≠ top up z := by
  cases a : f y with
  | none => cases h : up z <;> simp [rightSide,a,top,h]
  | some x =>
    intro eq
    have xz : x = z := by simpa [rightSide,a,top] using congrArg Prod.snd eq
    subst z
    simp [rightSide,a,top,out _ _ a] at eq

theorem shared_successors (up : H → Bool) (act : H → H → Prop)
    (closed : ∀ x y, up x = true → act x y → up y = true)
    (x y : H) (same : top up x = (0,x)) (edge : act x y) :
    top up y = (0,y) := by
  have h : up x = true := by
    cases hx : up x <;> simp [top,hx] at *
  simp [top,closed _ _ h edge]

#print axioms rectangle
#print axioms increasing
#print axioms fixed_direction
#print axioms length_order
#print axioms extra_edge
#print axioms separated
#print axioms shared_successors
end Projection
