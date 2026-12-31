import Std

/- The circuit is in OR/XOR normal form. Each position has a group and
   one of three ports. A set is represented by its membership predicate.
   Fresh is the kernel test of Bits.lean specialized to disjoint triples. -/
namespace Triples
variable {G : Type}
abbrev Pos (G : Type) := G × Fin 3
abbrev Mask (G : Type) := Pos G → Prop
def filled (X : Mask G) (g : G) : Prop := ∀ i, X (g,i)
def nonempty (X : Mask G) : Prop := ∃ p, X p
def plus (X : Mask G) (p : Pos G) : Mask G := fun y => X y ∨ y=p
def Fresh (C : Mask G → Prop) : Prop :=
  ∀ X, C X → nonempty X → ∀ p, ¬ X p → ∃ g, filled (plus X p) g
def diff (x y : Mask G) : Mask G := fun p => ¬ (x p ↔ y p)
def own (R : G → Fin 3) : Mask G := fun p => p.2 ≠ R p.1

theorem oneMissing (C : Mask G → Prop) (system : Fresh C)
    (X : Mask G) (kernel : C X) (ne : nonempty X) (no : ∀ g, ¬filled X g)
    (g : G) (i j : Fin 3) (a : ¬X (g,i)) (b : ¬X (g,j)) : i=j := by
  obtain ⟨u,h⟩ := system X kernel ne (g,i) a
  have q : u=g := by
    apply Classical.byContradiction
    intro z
    apply no u
    intro k
    rcases h k with t|t
    · exact t
    · exact False.elim (z (congrArg Prod.fst t))
  subst u
  rcases h j with t|t
  · exact False.elim (b t)
  · exact (congrArg Prod.snd t).symm

theorem maximal (C : Mask G → Prop) (system : Fresh C)
    (X : Mask G) (kernel : C X) (ne : nonempty X) (R : G → Fin 3)
    (used : ∀ g, ¬X (g,R g)) : X = own R := by
  funext p
  rcases p with ⟨g,i⟩
  apply propext
  constructor
  · intro h e; change i=R g at e; subst i; exact used g h
  · intro d
    apply Classical.byContradiction
    intro miss
    apply d
    exact oneMissing C system X kernel ne (fun a k => used a (k (R a))) g i (R g) miss (used g)

theorem freeSlice (C : Mask G → Prop) (system : Fresh C)
    (X : Mask G) (kernel : C X) (empty : G) (none : ∀ i, ¬X (empty,i))
    (hit : ∀ g, ¬filled X g) : ¬ nonempty X := by
  intro ne
  have h := oneMissing C system X kernel ne hit empty 0 1 (none 0) (none 1)
  exact (by decide : (0:Fin 3)≠1) h

/- Allow all seven proper subsets at a special group. Points in the
   other groups agree at a chosen representative. A parity observer
   rules out an entire difference at the special group. -/
theorem extra (C : Mask G → Prop) (system : Fresh C) (x y : Mask G)
    (kernel : C (diff x y)) (empty special : G)
    (none : ∀ i, x (empty,i) ↔ y (empty,i))
    (rep : ∀ g, g ≠ special → ∃ i, x (g,i) ↔ y (g,i))
    (observe : ¬filled (diff x y) special) : x=y := by
  have hit : ∀ g, ¬filled (diff x y) g := by
    intro g
    by_cases k : g=special
    · subst g; exact observe
    · obtain ⟨i,a⟩ := rep g k
      exact fun b => b i a
  have z := freeSlice C system (diff x y) kernel empty
    (fun i h => h (none i)) hit
  funext p
  apply propext
  apply Classical.byContradiction
  exact fun h => z ⟨p,h⟩

theorem chooseRep (C : Mask G → Prop) (system : Fresh C)
    (sub : ∀ a b, C a → C b → C (diff a b)) (R S : G → Fin 3)
    (g h : G) (different : R g ≠ S g) (same : R h=S h) :
    ¬C (own R) ∨ ¬C (own S) := by
  by_cases a : C (own R)
  · right
    intro b
    have u := sub _ _ a b
    have miss : ∀ t, ¬filled (diff (own R) (own S)) t := by
      intro t f
      have ex : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
      obtain ⟨i,w,z⟩ := ex (R t) (S t)
      exact f i ⟨fun _ => z,fun _ => w⟩
    have t := freeSlice C system _ u h (by
      intro i m
      apply m
      change (i≠R h ↔ i≠S h)
      rw [same]) miss
    apply t
    exact ⟨(g,R g),fun eq => eq.mpr different rfl⟩
  · exact Or.inl a

def triple (a b c : Bool) := (a ^^ b,b ^^ c,a || b || c)
def allThree := [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c => triple a b c
theorem five : allThree.eraseDups.length=5 := by decide
theorem cycle (a b c : Bool) : (a ^^ b) ^^ (b ^^ c) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem second (k : Nat) :
    5^(k+2) < 27*5^k ∧ 25*(27*5^k) = 27*5^(k+2) ∧ 27*5^k < 28*5^k := by
  have h : 0<(5:Nat)^k := Nat.pow_pos (by decide)
  rw [Nat.pow_add]
  omega
theorem nine : 5^3 ≤ (2:Nat)^7 ∧ 2^7 < (27:Nat)*5 := by decide

#print axioms oneMissing
#print axioms maximal
#print axioms freeSlice
#print axioms extra
#print axioms chooseRep
#print axioms five
#print axioms cycle
#print axioms second
#print axioms nine
end Triples
