import Std

namespace Address

/-- X indexes masks. A row contains the distinct codes from all legal
background histories at that mask. Y indexes chain prefixes. A high prefix
has just reached the queried threshold. A low one has not reached it yet.
This distinction keeps the next test fresh on both sides. -/
structure Interface (X Y J P Q : Type) where
  row : X → List Q
  right : Y → Q
  bit : X → J → Bool
  hi : Y → P → Prop
  lo : Y → P → Prop
  separateX : ∀ a b, a ≠ b → ∃ j, bit a j ≠ bit b j
  separateY : ∀ c d, c ≠ d → ∃ k, (hi c k ∧ lo d k) ∨ (hi d k ∧ lo c k)
  append : Y → Q → Q
  transport : ∀ x q, q ∈ row x → ∀ c d, right c = right d → append c q = append d q
  early : J → P → Y → Q → Q
  late : J → P → Q → Q
  test : J → P → Q → Bool
  move : ∀ a q, q ∈ row a → ∀ j k c, bit a j = false →
     late j k (append c q) = early j k c q
  yes : ∀ b q, q ∈ row b → ∀ j k c, bit b j = true → hi c k →
     test j k (early j k c q) = true
  no : ∀ b q, q ∈ row b → ∀ j k d, bit b j = true → lo d k →
     test j k (late j k (append d q)) = false

variable {X Y J P Q : Type} (G : Interface X Y J P Q)

theorem obstruction (a b : X) (u : Q) (ha : u ∈ G.row a) (hb : u ∈ G.row b)
    (j : J) (za : G.bit a j = false) (ob : G.bit b j = true)
    (c d : Y) (k : P) (hc : G.hi c k) (hd : G.lo d k) : G.right c ≠ G.right d := by
  intro eq
  have h := G.yes b u hb j k c ob hc
  rw [← G.move a u ha j k c za, G.transport a u ha c d eq, G.no b u hb j k d ob hd] at h
  contradiction

theorem alternatives :
    (∀ c d, G.right c = G.right d → c=d) ∨
    (∀ a b, a ≠ b → ∀ u, u ∈ G.row a → u ∉ G.row b) := by
  by_cases inj : ∀ c d, G.right c = G.right d → c=d
  · exact Or.inl inj
  right
  intro a b ne u ha hb
  apply inj
  intro c d eq
  apply Classical.byContradiction
  intro nd
  obtain ⟨j,sep⟩ := G.separateX a b ne
  obtain ⟨k,alt⟩ := G.separateY c d nd
  have dir (r t : X) (hr : u ∈ G.row r) (ht : u ∈ G.row t)
      (zr : G.bit r j = false) (ot : G.bit t j = true) : False := by
    rcases alt with ⟨hc,hd⟩|⟨hd,hc⟩
    · exact obstruction G r t u hr ht j zr ot c d k hc hd eq
    · exact obstruction G r t u hr ht j zr ot d c k hd hc eq.symm
  cases a0 : G.bit a j <;> cases b0 : G.bit b j
  · exact sep (a0.trans b0.symm)
  · exact dir a b ha hb a0 b0
  · exact dir b a hb ha b0 a0
  · exact sep (a0.trans b0.symm)

/-- The background need not be decoded by a separate register. Only
a lower bound on each row and the two orders of each suffix are used. -/
theorem amplify (xs : List X) (ys : List Y) (all : List Q) (h : Nat)
    (nx : xs.Nodup) (ny : ys.Nodup) (nq : ∀ x, (G.row x).Nodup)
    (big : ∀ x, h ≤ (G.row x).length)
    (left : ∀ x, G.row x ⊆ all) (right : ∀ y, G.right y ∈ all) :
    min (xs.length*h) ys.length ≤ all.length := by
  rcases alternatives G with inj | sep
  · have nd : (ys.map G.right).Nodup := by
      unfold List.Nodup
      apply List.pairwise_map.mpr
      exact ny.imp fun {a b} ne e => ne (inj a b e)
    have sub : ys.map G.right ⊆ all := by
      intro q mem
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      exact right a
    have l := nd.length_le_of_subset sub
    rw [List.length_map] at l
    omega
  · have nd : (xs.flatMap G.row).Nodup := by
      apply List.pairwise_flatMap.mpr
      refine ⟨fun x _ => nq x,?_⟩
      apply nx.imp
      intro a b ne p hp q hq eq
      rw [← eq] at hq
      exact sep a b ne p hp hq
    have sub : xs.flatMap G.row ⊆ all := by
      intro q mem
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp mem
      exact left a ha
    have l := nd.length_le_of_subset sub
    have count (rs : List X) : rs.length*h ≤ (rs.flatMap G.row).length := by
      induction rs with
      | nil => simp
      | cons a as ih =>
        rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatMap_cons,List.length_append]
        have h' := big a
        omega
    have result := count xs
    omega

/-- Once active, the table may return either bit exactly in the cell
x=false,y=true. A readdress or activation sets the conjunction. -/
def ok (x y z : Bool) : Prop :=
  (z = true → y = true) ∧ (x = true → y = true → z = true)

theorem init (x y : Bool) : ok x y (x && y) := by
  cases x <;> cases y <;> simp [ok]

theorem arriveX (y : Bool) : ok true y y := by
  cases y <;> simp [ok]

theorem arriveY (x : Bool) : ok x true true := by
  cases x <;> simp [ok]

theorem recover (x y z : Bool) (h : ok x y z) :
    ((y && !x) || z) = y := by
  cases x <;> cases y <;> cases z <;> simp_all [ok]

/-- The invariant permits both answers at the sole ambiguous input. -/
theorem two_cases : ok false true false ∧ ok false true true := by
  simp [ok]

#print axioms obstruction
#print axioms alternatives
#print axioms amplify
#print axioms recover
end Address
