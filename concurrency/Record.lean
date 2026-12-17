import Std

/- A global code is observed through the vector of guards for a_i.
   At saturation the observation map is injective. -/
namespace OrderRecord
variable {I K : Type}
abbrev Vec (I : Type) := I → Bool
def put [DecidableEq I] (x : Vec I) (i : I) (v : Bool) : Vec I :=
  fun j => if j = i then v else x j

structure Machine (I K : Type) where
  bit : K → I → Bool
  allowC : K → I → Bool
  a : I → K → K
  b : I → K → K

-- Anchor witnesses obtained from the local histories b, ba, c, cb.
-- No law about a or c is assumed when the corresponding query is stale.
structure Anchors [DecidableEq I] (m : Machine I K) : Prop where
  rootOrB : ∀ (x : Vec I) i, ∃ k, m.bit k = x ∧
    m.allowC k i = !(x i) ∧ (x i = true →
      m.allowC (m.a i k) i = true ∧ ∀ j, j ≠ i → m.bit (m.a i k) j = x j)
  rootOrC : ∀ (x : Vec I) i, ∃ k, m.bit k = x ∧
    m.bit (m.b i k) = put x i true

variable [DecidableEq I] (m : Machine I K) (h : Anchors m)
    (sat : ∀ k l, m.bit k = m.bit l → k = l)
include h sat

theorem guardC (k : K) (i : I) : m.allowC k i = !(m.bit k i) := by
  obtain ⟨l,e,g,_⟩ := h.rootOrB (m.bit k) i
  exact (congrArg (fun z => m.allowC z i) (sat l k e).symm).trans g

theorem writeA (k : K) (i : I) (a : m.bit k i = true) :
    m.bit (m.a i k) = put (m.bit k) i false := by
  obtain ⟨l,e,_,f⟩ := h.rootOrB (m.bit k) i
  obtain ⟨g,r⟩ := f a
  have lk := sat l k e
  subst l
  rw [guardC m h sat] at g
  funext j
  by_cases z : j = i
  · subst j
    simpa [put] using g
  · simpa [put,z] using r j z

theorem writeB (k : K) (i : I) :
    m.bit (m.b i k) = put (m.bit k) i true := by
  obtain ⟨l,e,g⟩ := h.rootOrC (m.bit k) i
  have lk := sat l k e
  subst l
  exact g

-- false selects ba; true selects ab, both after c.
def pair (i : I) (v : Bool) (k : K) :=
  if v then m.b i (m.a i k) else m.a i (m.b i k)

theorem pair_bit (k : K) (i : I) (v : Bool) (a : m.bit k i = true) :
    m.bit (pair m i v k) = put (m.bit k) i v := by
  cases v
  · unfold pair
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [writeA m h sat _ _ (by rw [writeB m h sat]; simp [put]),writeB m h sat]
    funext j
    by_cases z : j = i <;> simp [put,z]
  · unfold pair
    simp only [↓reduceIte]
    rw [writeB m h sat,writeA m h sat k i a]
    funext j
    by_cases z : j = i <;> simp [put,z]

def run (v : Vec I) (k : K) : List I → K
  | [] => k
  | i :: is => run v (pair m i (v i) k) is

theorem record (v : Vec I) (l : List I) (k : K) (nd : l.Nodup)
    (start : ∀ i ∈ l, m.bit k i = true) (j : I) :
    m.bit (run m v k l) j = if j ∈ l then v j else m.bit k j := by
  induction l generalizing k with
  | nil => simp [run]
  | cons i l ih =>
    obtain ⟨ni,nl⟩ := List.nodup_cons.mp nd
    have g := pair_bit m h sat k i (v i) (start i (by simp))
    have pre : ∀ r ∈ l, m.bit (pair m i (v i) k) r = true := by
      intro r hr
      have ne : r ≠ i := fun e => ni (e ▸ hr)
      rw [g]
      simpa [put,ne] using start r (by simp [hr])
    rw [run,ih _ nl pre,g]
    by_cases e : j = i
    · subst j; simp [put]
    · simp [put,e]

theorem recover_all (l : List I) (k : K) (nd : l.Nodup)
    (all : ∀ i, i ∈ l) (start : ∀ i, m.bit k i = true) (v : Vec I) :
    m.bit (run m v k l) = v := by
  funext j
  simp [record m h sat v l k nd (fun i _ => start i) j, all j]

#print axioms recover_all
end OrderRecord


namespace OrderRecord
variable {I K : Type} [DecidableEq I]
    (m : Machine I K) (h : Anchors m)
    (sat : ∀ k l, m.bit k = m.bit l → k = l)
include h sat

-- Only coordinates in l have to be run, other coordinates can stay
-- frozen at anchor histories. The two target vectors may differ elsewhere.
theorem separate (v w : Vec I) (l : List I) (k : K) (nd : l.Nodup)
    (start : ∀ i ∈ l, m.bit k i = true) (j : I) (inside : j ∈ l)
    (ne : v j ≠ w j) : run m v k l ≠ run m w k l := by
  intro e
  have eq := congrArg (fun z => m.bit z j) e
  simp only [record m h sat v l k nd start, record m h sat w l k nd start,
    inside, ↓reduceIte] at eq
  exact ne eq

#print axioms separate
end OrderRecord

namespace OrderRecord
variable {I K : Type} [DecidableEq I]

-- At the four-event witness the anchor for bit 1 is d.
-- askD k i is the guard for d at a=absent.
-- The hypotheses below only constrain fresh queries and actual successors.
structure Four (m : Machine I K) (askD : K → I → Bool) : Prop where
  label : ∀ k i, m.bit k i = !(m.allowC k i)
  anchor : ∀ (x : Vec I) i, ∃ k, m.bit k = x ∧
    (x i = false → askD k i = true ∧ m.bit (m.b i k) = put x i true) ∧
    (x i = true → m.allowC (m.a i k) i = true ∧
      ∀ j, j ≠ i → m.bit (m.a i k) j = x j)
  afterC : ∀ (x : Vec I) i, ∃ k, askD k i = false ∧ askD (m.b i k) i = false ∧
    ∀ j, j ≠ i → m.bit k j = x j ∧ m.bit (m.b i k) j = x j

theorem fourAnchors (m : Machine I K) (askD : K → I → Bool) (h : Four m askD)
    (sat : ∀ k l, m.bit k = m.bit l → k = l) : Anchors m := by
  have force : ∀ k i, askD k i = false → m.bit k i = true := by
    intro k i d
    obtain ⟨l,e,g,_⟩ := h.anchor (m.bit k) i
    have same := sat l k e
    subst l
    cases eq : m.bit k i with
    | true => rfl
    | false => have t := (g eq).1; simp [d] at t
  constructor
  · intro x i
    obtain ⟨k,e,_,a⟩ := h.anchor x i
    refine ⟨k,e,?_,a⟩
    rw [← e,h.label]
    simp
  · intro x i
    cases eq : x i with
    | false =>
      obtain ⟨k,e,g,_⟩ := h.anchor x i
      exact ⟨k,e,(g eq).2⟩
    | true =>
      obtain ⟨k,d,b,z⟩ := h.afterC x i
      refine ⟨k,?_,?_⟩
      · funext j
        by_cases t : j = i
        · subst j; exact (force k i d).trans eq.symm
        · exact (z j t).1
      · funext j
        by_cases t : j = i
        · subst j; simpa [put] using force _ i b
        · simpa [put,t] using (z j t).2

#print axioms fourAnchors
end OrderRecord
