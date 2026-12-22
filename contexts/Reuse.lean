import Std

namespace FirstAttainment
open Classical
variable {Q X Y J K : Type}

/-- Left and right refer to the joint image families, unioned over markers.
Early and late are table lookups. The probe may first complete the left
signals. An absent left trigger makes their two orders agree. -/
structure Probe (Q X Y J K : Type) where
  x : X → J → Bool
  y : Y → K → Bool
  A : X → Q → Prop
  B : Y → Q → Prop
  dx : ∀ a b, (∀ i, x a i=x b i) → a=b
  dy : ∀ a b, (∀ i, y a i=y b i) → a=b
  left : ∀ j, ∃ a, x a j=true
  put : K → Q → Q
  early : J → K → Q → Q
  late : J → K → Q → Q
  test : X → J → K → Q → Bool
  hold : ∀ a q k, A a q → A a (put k q)
  swap : ∀ a q j k, A a q → x a j=false → late j k (put k q) = early j k q
  allow : ∀ a q j k, A a q → x a j=true → test a j k (late j k q)=true
  deny : ∀ a q j k, A a q → x a j=true → test a j k (early j k q)=false
  read : ∀ b q a j k, B b q → x a j=true → test a j k (late j k q) = !(y b k)
  fill : ∀ a b q, A a q → B b q →
    ∃ a' b' p j k, A a' p ∧ B b' p ∧ x a' j=true ∧ y b' k=true

variable (P : Probe Q X Y J K)

theorem sameLeft (a b : X) (q : Q) (ha : P.A a q) (hb : P.A b q) (k : K) : a=b := by
  have one (u v : X) (hu : P.A u q) (hv : P.A v q) (j : J)
      (yes : P.x u j=true) (no : P.x v j=false) : False := by
    have eq := P.allow u _ j k (P.hold u q k hu) yes
    rw [P.swap v q j k hv no,P.deny u q j k hu yes] at eq
    contradiction
  apply P.dx
  intro j
  cases a1 : P.x a j <;> cases b1 : P.x b j
  · rfl
  · exact False.elim (one b a hb ha j b1 a1)
  · exact False.elim (one a b ha hb j a1 b1)
  · rfl

theorem sameRight (a b : Y) (q : Q) (ha : P.B a q) (hb : P.B b q) (j : J) : a=b := by
  obtain ⟨u,yes⟩ := P.left j
  apply P.dy
  intro k
  have eq := (P.read a q u j k ha yes).symm.trans (P.read b q u j k hb yes)
  simpa using eq

theorem different (a : X) (b : Y) (q : Q) (ha : P.A a q) (hb : P.B b q) : False := by
  obtain ⟨x,y,p,j,k,hx,hy,f,g⟩ := P.fill a b q ha hb
  have eq := P.read y p x j k hy f
  rw [g,P.allow x p j k hx f] at eq
  contradiction

/-- One step from an unowned empty-row code cannot enter a privately
owned empty row. A second signal would leave distinguishable labels in
the two orders. -/
theorem stays (u v : Q → Q) (z : Q) (loose owned i j : Q → Prop)
    (hr : loose z) (hu : ∀ a, loose a → loose (u a) ∨ owned (u a))
    (hv : ∀ a, loose a → loose (v a) ∨ owned (v a))
    (pu : ∀ a, owned a → i (u a)) (pv : ∀ a, owned a → j (v a))
    (sep : ∀ a, j a → ¬ (loose a ∨ owned a ∨ i a))
    (comm : v (u z) = u (v z)) : loose (u z) := by
  rcases hu z hr with ok|bad
  · exact ok
  exfalso
  have hit := pv _ bad
  rw [comm] at hit
  apply sep _ hit
  rcases hv z hr with a|a
  · rcases hu _ a with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (pu _ a))

/-- Disjoint labels each have a representative in the small pool. -/
theorem charge {U : Type} (labels : List U) (pool : List Q) (R : U → Q → Prop)
    (nd : labels.Nodup) (reachable : ∀ u, ∃ q, q ∈ pool ∧ R u q)
    (sep : ∀ a b q, R a q → R b q → a=b) : labels.length ≤ pool.length := by
  let z := fun u => Classical.choose (reachable u)
  have spec (u : U) : z u ∈ pool ∧ R u (z u) := Classical.choose_spec (reachable u)
  have distinct : (labels.map z).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply nd.imp
    intro a b ne eq
    exact ne (sep a b _ ((congrArg (R a) eq).mp (spec a).2) (spec b).2)
  have sub : labels.map z ⊆ pool := by
    intro p mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact (spec u).1
  simpa using distinct.length_le_of_subset sub

theorem hitEdge {U : Type} (labels : List U) (pool : List Q) (R : U → Q → Prop)
    (T : Q → Prop) (write : Q → Q)
    (nd : labels.Nodup)
    (edge : ∀ a, ∃ p, R a p ∧ R a (write p) ∧
      (¬T p → p ∈ pool) ∧ (¬T (write p) → write p ∈ pool))
    (leaves : ∀ p, T p → ¬T (write p))
    (sep : ∀ a b q, R a q → R b q → a=b) : labels.length ≤ pool.length := by
  apply charge labels pool R nd _ sep
  intro u
  obtain ⟨p,h,g,e,f⟩ := edge u
  by_cases t : T p
  · exact ⟨_,f (leaves _ t),g⟩
  · exact ⟨_,e t,h⟩

theorem blind (ys : List Y) (pool : List Q) (j : J) (q : Nat) (nd : ys.Nodup)
    (terminal : ∀ y, ∃ z, z ∈ pool ∧ P.B y z)
    (bound : pool.length ≤ 2*q) : ys.length ≤ 2*q := by
  apply Nat.le_trans _ bound
  exact charge ys pool P.B nd terminal (fun a b p ha hb => sameRight P a b p ha hb j)

theorem small (m d labels outside : Nat) (d3 : 8 ≤ m) (half : m=2*d)
    (sizes : labels=m+d) (capacity : outside=m+2) (fit : labels ≤ outside) : False := by
  omega

theorem overhead (m : Nat) : 4*m*m + 4*m = 4*m*(m+1) := by
  rw [Nat.mul_add,Nat.mul_one]

theorem recover (c d w : Bool) : xor (xor (xor (xor c d) w) c) d = w := by
  cases c <;> cases d <;> cases w <;> rfl

#print axioms sameLeft
#print axioms sameRight
#print axioms different
#print axioms stays
#print axioms hitEdge
#print axioms blind
#print axioms small
#print axioms overhead
#print axioms recover
end FirstAttainment
