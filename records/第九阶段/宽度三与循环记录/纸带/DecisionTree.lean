import Std
/-!
Pure inference rules for finite comparison decision trees. No controller table
or solver is trusted by these general theorems. Decoder labels may be arbitrary.
-/
namespace Adaptive
variable {I J X Y U : Type}
inductive Tree (I Y : Type) where
  | leaf (answer : Y)
  | ask (i : I) (no yes : Tree I Y)
open Tree

def run (o : X → I → Bool) (x : X) : Tree I Y → Y
  | leaf y => y
  | ask i u v => if o x i then run o x v else run o x u

def depth : Tree I Y → Nat
  | leaf _ => 0
  | ask _ u v => max (depth u) (depth v) + 1

def tests : Tree I Y → List I
  | leaf _ => []
  | ask k u v => k :: (tests u ++ tests v)

theorem slots (t : Tree I Y) : (tests t).length < 2 ^ depth t := by
  induction t with
  | leaf => simp [tests,depth]
  | ask i u v hu hv =>
    have a := Nat.pow_le_pow_right (by decide : 2>0) (Nat.le_max_left (depth u) (depth v))
    have b := Nat.pow_le_pow_right (by decide : 2>0) (Nat.le_max_right (depth u) (depth v))
    simp only [tests,List.length_cons,List.length_append,depth,Nat.pow_succ]
    omega

variable (o : X → I → Bool) (f : X → Y)

def Valid (A : X → Prop) (t : Tree I Y) :=
  ∀ x, A x → run o x t = f x

def Hard (A : X → Prop) (d : Nat) :=
  ∀ t : Tree I Y, depth t ≤ d → ¬ Valid o f A t

def Need (A : X → Prop) (i : I) :=
  ∃ x y, A x ∧ A y ∧ f x ≠ f y ∧ ∀ j, j ≠ i → o x j = o y j

theorem equal (t : Tree I Y) {x y : X}
    (h : ∀ i, i ∈ tests t → o x i = o y i) :
    run o x t = run o y t := by
  induction t with
  | leaf => rfl
  | ask i u v hu hv =>
    simp only [tests,List.mem_cons,List.mem_append] at h
    simp only [run,h i (Or.inl rfl), hu (fun j g => h j (.inr (.inl g))),
      hv (fun j g => h j (.inr (.inr g)))]

theorem necessary {A : X → Prop} {i : I} {t : Tree I Y}
    (ok : Valid o f A t) (h : Need o f A i) : i ∈ tests t := by
  obtain ⟨x,y,hx,hy,ne,eq⟩ := h
  apply Classical.byContradiction
  intro absent
  apply ne
  rw [← ok x hx, ← ok y hy]
  exact equal o t (fun j g => eq j (fun h => absent (h ▸ g)))

theorem base {A : X → Prop} {d : Nat} (qs : List I)
    (diff : qs.Nodup) (large : 2^d ≤ qs.length)
    (req : ∀ i, i ∈ qs → Need o f A i) : Hard o f A d := by
  intro t short solves
  have sub : qs ⊆ tests t := fun i h => necessary o f solves (req i h)
  have lt := slots t
  have a := diff.length_le_of_subset sub
  have b := Nat.pow_le_pow_right (by decide : 2>0) short
  omega

theorem branch [Nonempty I] {A : X → Prop} {d : Nat}
    (h : ∀ i, ∃ (b : Bool) (C : X → Prop), (∀ x, C x → A x ∧ o x i = b) ∧ Hard o f C d) :
    Hard o f A (d+1) := by
  intro t short solves
  cases t with
  | leaf y =>
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨_,_,p,hc⟩ := h i
    exact hc (leaf y) (Nat.zero_le _) (fun x g => solves x (p x g).1)
  | ask i u v =>
    obtain ⟨b,C,p,hc⟩ := h i
    simp [depth] at short
    cases b with
    | false =>
      apply hc u (by omega)
      intro x g
      have a := solves x (p x g).1
      simpa [run,(p x g).2] using a
    | true =>
      apply hc v (by omega)
      intro x g
      have a := solves x (p x g).1
      simpa [run,(p x g).2] using a

/- A query can become a constant or a query between two retained positions. -/
def translate (a : I → Sum Bool J) : Tree I Y → Tree J Y
  | leaf y => leaf y
  | ask i u v =>
    match a i with
    | .inl false => translate a u
    | .inl true => translate a v
    | .inr j => ask j (translate a u) (translate a v)

theorem bounded (a : I → Sum Bool J) (t : Tree I Y) :
    depth (translate a t) ≤ depth t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask i u v hu hv =>
    cases e : a i with
    | inl b => cases b <;> simp only [translate,e,depth] <;> omega
    | inr j => simp only [translate,e,depth]; omega

theorem simulate (p : U → J → Bool) (a : I → Sum Bool J)
    (embed : U → X)
    (ans : ∀ z i, o (embed z) i = Sum.elim id (p z) (a i))
    (t : Tree I Y) (z : U) :
    run p z (translate a t) = run o (embed z) t := by
  induction t with
  | leaf => rfl
  | ask i u v hu hv =>
    cases e : a i with
    | inl b => cases b <;> simp [run,translate,e,ans,hu,hv]
    | inr j => simp [run,translate,e,ans,hu,hv]

theorem reduce (p : U → J → Bool) (a : I → Sum Bool J)
    (embed : U → X)
    (ans : ∀ z i, o (embed z) i = Sum.elim id (p z) (a i))
    {d : Nat} (h : Hard p (f ∘ embed) (fun _ => True) d) :
    Hard o f (fun _ => True) d := by
  intro t short solves
  apply h (translate a t) (Nat.le_trans (bounded a t) short)
  intro z _
  rw [simulate o p a embed ans]
  exact solves (embed z) trivial

#print axioms slots
#print axioms necessary
#print axioms base
#print axioms branch
#print axioms bounded
#print axioms simulate
#print axioms reduce
end Adaptive
