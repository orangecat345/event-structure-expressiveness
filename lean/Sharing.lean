import Expressiveness

namespace Expressiveness
variable {I T B S : Type}

/-- A decoded record. Time bin and local output are both observable. -/
def recover (D : T → B → I) (x : T × B) : I := D x.1 x.2
def emit (enc : T → I → B) (z : I) (t : T) : T × B := (t,enc t z)

/-- Count the three joint records with prescribed decoded indices.
    A list of bins explicitly represents the local uniform sample space. -/
def tally [DecidableEq I] (D : T → B → I) (enc : T → I → B)
    (bins : List T) (z i : I) : Nat :=
  (bins.filter (fun t => decide (recover D (emit enc z t) = i))).length

def entry [DecidableEq I] (D : T → B → I) (enc : T → I → B)
    (bins : List T) (seeds : List I) (i j k : I) :=
  (seeds.map (fun z => tally D enc bins z i * tally D enc bins z j *
      tally D enc bins z k)).sum

theorem tally_exact [DecidableEq I] (D : T → B → I) (enc : T → I → B)
    (left : ∀ t z, D t (enc t z) = z) (bins : List T) (z i : I) :
    tally D enc bins z i = if z = i then bins.length else 0 := by
  by_cases h : z = i <;> simp [tally,recover,emit,left,h]

/-- Local decoding turns the unnormalised joint tensor into a scalar diagonal. -/
theorem decoded_diagonal [DecidableEq I] (D : T → B → I) (enc : T → I → B)
    (left : ∀ t z, D t (enc t z) = z) (bins : List T) (seeds : List I)
    (once : ∀ i, seeds.count i = 1) (i j k : I) :
    entry D enc bins seeds i j k =
    if i = j ∧ i = k then bins.length^3 else 0 := by
  have aux : ∀ l : List I, entry D enc bins l i j k =
      if i = j ∧ i = k then l.count i * bins.length^3 else 0 := by
    intro l
    induction l with
    | nil => simp [entry]
    | cons z l ih =>
      unfold entry at ih ⊢
      rw [List.map_cons,List.sum_cons,ih]; simp only [tally_exact D enc left]
      by_cases h : z = i
      · subst z
        by_cases a : j = i <;> by_cases b : k = i <;>
          simp [a,b,Ne.symm,Nat.add_mul,Nat.pow_succ,Nat.add_comm]
      · simp [h]
  rw [aux,once,Nat.one_mul]

/-- Positive support of a latent-state product law is a union of rectangles.
    A diagonal support forces an injective choice of latent states. -/
theorem shared_seed_bound (A B C : S → I → Prop)
    (diag : ∀ i j k, (∃ s, A s i ∧ B s j ∧ C s k) ↔ i = j ∧ i = k) :
    ∃ encode : I → S, Function.Injective encode := by
  apply diagonal_cut (fun i s => A s i) (fun s j => B s j ∧ C s j)
  intro i j
  rw [diag]
  simp
end Expressiveness
