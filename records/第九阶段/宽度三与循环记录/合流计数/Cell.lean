import Std
/- A cell's four symbols are a = 00, b = 10, c = 01, d = 11.
   Equality after fresh extensions is the actual determinism requirement. -/
namespace Cell
variable {α : Type} {a b c d : α}

def Holds (a b c d : α) : Prop := (a=b → c=d) ∧ (a=c → b=d)
def Both (a b c d : α) : Prop := a≠b ∧ a≠c ∧ c≠d ∧ b≠d
def ReadI (a b c d : α) : Prop := a≠b ∧ a≠d ∧ c≠b ∧ c≠d
def ReadJ (a b c d : α) : Prop := a≠c ∧ a≠d ∧ b≠c ∧ b≠d

theorem forced (i j : α → α) (ib : i a=b) (jd : j b=d)
    (jc : j a=c) (id : i c=d) : Holds a b c d := by
  constructor
  · intro e; exact jc.symm.trans ((congrArg j e).trans jd)
  · intro e; exact ib.symm.trans ((congrArg i e).trans id)

theorem inactive (h : Holds a b c d) (e : a=b ∨ a=c) :
    (a=b ∧ c=d) ∨ (a=c ∧ b=d) := by
  exact Or.imp (fun k => ⟨k,h.left k⟩) (fun k => ⟨k,h.right k⟩) e

theorem alternatives (e : a≠b) (f : a≠c) :
    Both a b c d ∨ (b=c ∧ b=d) ∨ ReadI a b c d ∨ ReadJ a b c d := by
  by_cases g : b=d
  · subst d
    by_cases h : b=c
    · exact .inr (.inl ⟨h,rfl⟩)
    · exact .inr (.inr (.inl ⟨e,e,Ne.symm h,Ne.symm h⟩))
  · by_cases h : c=d
    · subst d
      exact .inr (.inr (.inr ⟨f,f,g,g⟩))
    · exact .inl ⟨e,f,h,g⟩

theorem crossing (e : a≠b) (f : a≠c) (h : ¬Both a b c d)
    (inside : ¬ReadI a b c d) : a≠d ∧ c=d := by
  by_cases t : c=d
  · exact ⟨fun z => f (z.trans t.symm),t⟩
  · by_cases u : b=d
    · exact False.elim (inside ⟨e,fun z => e (z.trans u.symm),
        fun z => t (z.trans u),t⟩)
    · exact False.elim (h ⟨e,f,t,u⟩)

def read (a b c d : α) : Bool → Bool → α
| false,false => a
| true,false => b
| false,true => c
| true,true => d

theorem edge (h : Both a b c d) (i j u v : Bool)
    (obs : read a b c d i j = read a b c d u v) :
    (i=u ∧ j=v) ∨ (i=(!u) ∧ j=(!v)) := by
  rcases h with ⟨e,f,g,k⟩
  cases i <;> cases j <;> cases u <;> cases v <;>
    simp [read,e,f,g,k,Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm k] at *

theorem crossZero (e : a≠b) (f : a≠c) (h : ¬Both a b c d)
    (inside : ¬ReadI a b c d) (i j : Bool) :
    read a b c d i j=a ↔ i=false ∧ j=false := by
  have g := (crossing e f h inside).1
  cases i <;> cases j <;> simp [read, Ne.symm e,Ne.symm f,Ne.symm g]

theorem binary (u v w z : Bool) (e : u≠v) (f : u≠w) :
    v=w ∧ (z=u ∨ z=v) := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp_all

def cstep (i j z : Bool) := if i==j then i else z
theorem phaseUnique (F : Bool → Bool → Bool → Bool)
    (eq : ∀ i z, F i i z=i) (hold : ∀ i j z, i≠j → F i j z=z) :
    F=cstep := by
  funext i j z
  by_cases k : i=j
  · subst j; exact (eq i z).trans (by cases i <;> rfl)
  · rw [hold i j z k]; cases i <;> cases j <;> simp_all [cstep]

theorem phaseNeedsMemory (F : Bool → Bool → Bool)
    (m : ∀ i j z, i≠j → F i j=z) : False := by
  have a := m true false true (by decide)
  have b := m true false false (by decide)
  simp_all

#print axioms forced
#print axioms inactive
#print axioms alternatives
#print axioms crossing
#print axioms edge
#print axioms crossZero
#print axioms binary
#print axioms phaseUnique
#print axioms phaseNeedsMemory
end Cell
