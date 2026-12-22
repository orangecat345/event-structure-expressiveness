import Std
namespace Exposure
variable {X Y Q R I : Type}

-- Recovering the selected bit by the left-storage implementation.
-- A stored left bit and a tap are interchangeable to the Y update.
theorem restore (b : Bool) (tap : Bool)
    (mem seen : Bool) (hm : tap = false → mem=b) (hs : tap = true → seen=b) :
    (if tap then seen else mem) = b := by
  cases tap
  · exact hm rfl
  · exact hs rfl

theorem hidden (x y : Bool) (miss : x = false ∨ y = false) :
    (x && y) = false := by
  rcases miss with h|h <;> simp [h]

-- Masked selection makes the two append operations commute on a strict
-- implementation. A left column b has the trigger, but some input codes
-- at b also occur without the trigger.
structure Grid (X Y Q R : Type) where
  z : R → X → Q
  before : Y → Q → Q
  add : Bool → Q → Q
  after : Y → Q → Q
  x : X → Bool
  y : Y → Bool
  test : X → Q → Bool
  square : ∀ r b t, add (x b && y t) (before t (z r b)) = after t (z r b)
  exact : ∀ r b t, x b = true → test b (after t (z r b)) = y t

def shared (G : Grid X Y Q R) (b : X) (q : Q) : Prop :=
  (∃ r, G.z r b = q) ∧ ∃ s a, G.z s a = q ∧ G.x a = false

theorem recover (G : Grid X Y Q R) (b : X) (q : Q)
    (hit : G.x b = true) (both : shared G b q) (t : Y) :
    G.test b (G.add false (G.before t q)) = G.y t := by
  obtain ⟨⟨r,hr⟩,⟨s,a,ha,zero⟩⟩ := both
  have eq := G.square s a t
  rw [ha,zero,Bool.false_and] at eq
  rw [eq,←hr]
  exact G.exact r b t hit

theorem separated (G : Grid X Y Q R) (b : X) (q p : Q)
    (hit : G.x b = true) (a : shared G b q) (d : shared G b p)
    (s t : Y) (eq : G.before s q = G.before t p) : G.y s = G.y t := by
  rw [←recover G b q hit a s,←recover G b p hit d t,eq]

-- A fixed start with a collision on both axes would identify two
-- different right answers.
theorem clash (G : Grid X Y Q R) (r : R) (a b : X) (s t : Y)
    (zero : G.x a = false) (one : G.x b = true) (diff : G.y s ≠ G.y t)
    (left : G.z r a = G.z r b)
    (right : G.before s (G.z r a) = G.before t (G.z r a)) : False := by
  have both : shared G b (G.z r a) := ⟨⟨r,left.symm⟩,⟨r,a,rfl,zero⟩⟩
  exact diff (separated G b _ _ one both both s t right)

-- Private states have an unambiguous sign and their generating set of
-- bits is a subset of that of every other occurrence of the same code.
def privateAt (word : X → I → Bool) (use : X → Q → Prop) (b : X) (q : Q) : Prop :=
  use b q ∧ ∀ a, use a q → ∀ j, word b j = true → word a j = true

theorem owner (word : X → I → Bool) (sign : X → Bool) (use : X → Q → Prop)
    (read : ∀ a b q, use a q → use b q → sign a = sign b)
    (inj : ∀ a b, sign a = sign b → (∀ j, word a j = word b j) → a=b)
    (a b : X) (q : Q)
    (sa : privateAt word use a q) (sb : privateAt word use b q) : a=b := by
  apply inj a b (read _ _ _ sa.1 sb.1)
  intro j
  have f := sa.2 b sb.1 j
  have g := sb.2 a sa.1 j
  cases ha : word a j <;> cases hb : word b j <;> simp_all

-- Generic bounded union charge. A token carries an output code. Within
-- each class in 'rows' it appears only once.
theorem charge (rows : List (List Q)) (codes : List Q)
    (nd : ∀ r ∈ rows, r.Nodup)
    (disj : rows.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ≠ y))
    (sub : ∀ r ∈ rows, r ⊆ codes) :
    rows.flatten.length ≤ codes.length := by
  have h : rows.flatten.Nodup := List.pairwise_flatten.mpr ⟨nd,disj⟩
  apply h.length_le_of_subset
  intro x hx
  obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp hx
  exact sub _ hr hx

theorem total (m n d K k warm privateCount extras : Nat)
    (required : 2*m*n*k ≤ warm+extras)
    (once : privateCount ≤ K) (privateCost : warm ≤ n*privateCount)
    (sharedCost : extras ≤ d*m*K) :
    2*m*n*k ≤ (n+d*m)*K := by
  have p := Nat.mul_le_mul_left n once
  rw [Nat.add_mul]
  exact Nat.le_trans required (Nat.add_le_add (Nat.le_trans privateCost p) sharedCost)

-- A mixed orientation is completely recovered if each coordinate can
-- be compared to a forced answer by the same suffix.
theorem record (z : (I → Bool) → Q) (decode : Q → I → Bool)
    (comparison : ∀ w i, ∃ v : Q, z w = v ∧ decode v i = w i)
    (w u : I → Bool) (eq : z w = z u) : w=u := by
  funext i
  obtain ⟨a,ha,ea⟩ := comparison w i
  obtain ⟨b,hb,eb⟩ := comparison u i
  rw [←ea,←eb,←ha,←hb,eq]

#print axioms restore
#print axioms hidden
#print axioms recover
#print axioms separated
#print axioms clash
#print axioms owner
#print axioms charge
#print axioms total
#print axioms record
end Exposure
