import Std

namespace Context
variable {Q H I : Type}

-- a=i_t, b=j_t, c=i_s, d=j_s. Marked swaps give the middle equality.
theorem collision (a b c d : Q) (m f g l : Q → Q) (p : Q → Bool)
    (central : f (m a) = g (m d))
    (left : p (l (f (m b))) = true)
    (right : p (l (g (m c))) = false) :
    ¬(a = b ∧ c = d) := by
  rintro ⟨rfl,rfl⟩
  rw [central, right] at left
  contradiction

-- One list entry per possible collision (history, unordered pair of columns).
theorem free_layer (n : Nat) (tests : List I) (bad : Nat → I → Prop)
    (many : tests.length < n)
    (single : ∀ t s, t < s → s < n → ∀ i ∈ tests, ¬(bad t i ∧ bad s i)) :
    ∃ t, t < n ∧ ∀ i ∈ tests, ¬bad t i := by
  classical
  apply Classical.byContradiction
  intro fail
  have someTest : ∀ t : Nat, ∃ i, i ∈ tests ∧ (t < n → bad t i) := by
    intro t
    have inside : min t (n-1) < n := by omega
    by_cases h : ∃ i ∈ tests, bad (min t (n-1)) i
    · obtain ⟨i,hi,b⟩ := h
      refine ⟨i,hi,fun ht => ?_⟩
      simpa [show min t (n-1) = t by omega] using b
    · exact False.elim (fail ⟨_,inside,fun i hi b => h ⟨i,hi,b⟩⟩)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice someTest
  have nd : ((List.range n).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro t s ht hs ts eq
    apply single t s ts (List.mem_range.mp hs) (f s) (hf s).1
    exact ⟨eq ▸ (hf t).2 (List.mem_range.mp ht),(hf s).2 (List.mem_range.mp hs)⟩
  have sub : (List.range n).map f ⊆ tests := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
    exact (hf t).1
  have bound := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range] at bound
  omega

theorem cost (n : Nat) (codes : List Q) (z : Nat → Q)
    (reach : ∀ i < n, z i ∈ codes)
    (free : ∀ i j, i < j → j < n → z i ≠ z j) :
    n ≤ codes.length := by
  have nd : ((List.range n).map z).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    exact fun _ hj lt => free _ _ lt (List.mem_range.mp hj)
  have sub : (List.range n).map z ⊆ codes := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact reach t (List.mem_range.mp ht)
  simpa using nd.length_le_of_subset sub

-- The two possible changes of a bit give opposite, distinct shifts modulo 3.
def tick (c : Fin 3) (a : Bool) := if a then c + 1 else c

theorem no_chain : ∀ (u v : Fin 3) (a b c : Bool), u ≠ v →
    tick u a = tick v b → tick u b ≠ tick v c := by decide

theorem different : ∀ (u : Fin 3) (a b : Bool), tick u a = tick u b → a = b := by decide

-- R is the matching from the i row to the j row.
def matchAt (i j : H → Q) (x y : H) : Prop := i x = j y

theorem matching (i j : H → Q)
    (hi : ∀ x y, i x = i y → x=y) (hj : ∀ x y, j x = j y → x=y)
    (x y v w : H) (a : matchAt i j x y) (b : matchAt i j v w) :
    (x=v ↔ y=w) := by
  unfold matchAt at *
  constructor
  · intro e
    subst v
    exact hj _ _ (a.symm.trans b)
  · intro e
    subst w
    exact hi _ _ (a.trans b.symm)

-- Label U by (0,h). Only matched images in V and W use the same label.
def side (tag : Nat) (f : H → Option H) (x : H) : Nat × H :=
  match f x with
  | some h => (0,h)
  | none => (tag,x)

theorem disjoint (f g : H → Option H)
    (noOverlap : ∀ x y h, f y = some h → g x ≠ some h)
    (x y : H) : side 1 f y ≠ side 2 g x := by
  unfold side
  cases a : f y <;> cases b : g x <;> simp
  intro eq
  exact noOverlap x y _ a (by rw [eq]; exact b)

theorem agrees (f g : H → Option H) (x y : H)
    (ifwd : g x = some y) (ibwd : f y = some x) :
    (0,x) = side 1 f y ∧ side 2 g x = (0,y) := by
  simp [side,ifwd,ibwd]

-- A function on two overlapping sources is well defined precisely when
-- the two prescriptions agree on every cross equality.
theorem glue {S : Type} (i j : H → Q) (u v : H → S)
    (hi : ∀ x y, i x = i y → x=y) (hj : ∀ x y, j x = j y → x=y)
    (agree : ∀ x y, i x = j y → u x = v y)
    (a b : Bool) (x y : H) (same : (if a then i x else j x) =
                                      (if b then i y else j y)) :
    (if a then u x else v x) = (if b then u y else v y) := by
  cases a <;> cases b <;> simp at *
  · exact congrArg v (hj x y same)
  · exact (agree y x same.symm).symm
  · exact agree x y same
  · exact congrArg u (hi x y same)

#print axioms collision
#print axioms free_layer
#print axioms cost
#print axioms no_chain
#print axioms different
#print axioms matching
#print axioms disjoint
#print axioms agrees
#print axioms glue
end Context
