import Std
namespace Parity

variable {W B Q X : Type} {n : Nat}

-- w consists of a word and one of its distinct inner palette slots.
-- A code used at a second word can only occur in one replica.
def reused (word : W → B) (z : W → Fin n → Q) (q : Q) : Prop :=
  ∃ w u i j, word w ≠ word u ∧ z w i = q ∧ z u j = q

theorem index (word : W → B) (z : W → Fin n → Q)
    (same : ∀ w u i j, z w i = z u j → word w ≠ word u → i=j)
    (w u : W) (i j : Fin n) (eq : z w i = z u j)
    (many : reused word z (z w i)) : i=j := by
  by_cases d : word w = word u
  · obtain ⟨a,b,k,l,ne,fa,fb⟩ := many
    by_cases h : word w = word a
    · have g : word w ≠ word b := fun e => ne (h.symm.trans e)
      exact (same w b i l fb.symm g).trans
        (same u b j l (eq.symm.trans fb.symm) (d ▸ g)).symm
    · exact (same w a i k fa.symm h).trans
        (same u a j k (eq.symm.trans fa.symm) (d ▸ h)).symm
  · exact same w u i j eq d

-- Charge a repeated code by inner vertex, and a single-word code by replica.
theorem charge (word : W → B) (v : W → Fin n → Fin n) (z : W → Fin n → Q)
    (localInj : ∀ w u i, z w i = z u i → word w = word u → w=u)
    (apart : ∀ w u i j, z w i = z u j → word w ≠ word u → i=j ∧ v w i ≠ v u j) :
    ∃ c : W → Fin n → Fin n, ∀ w u i j,
      z w i = z u j → c w i = c u j → w=u ∧ i=j := by
  classical
  let c (w : W) (i : Fin n) := if reused word z (z w i) then v w i else i
  refine ⟨c,?_⟩
  intro w u i j eq h
  by_cases many : reused word z (z w i)
  · have ij := index word z (fun _ _ _ _ e d => (apart _ _ _ _ e d).1) w u i j eq many
    have hv : v w i = v u j := by simpa [c,←eq,many] using h
    have same : word w = word u := by
      exact Classical.byContradiction fun ne => (apart w u i j eq ne).2 hv
    subst j
    exact ⟨localInj _ _ _ eq same,rfl⟩
  · have ij : i=j := by simpa [c,←eq,many] using h
    have same : word w = word u :=
      Classical.byContradiction fun ne => many ⟨w,u,i,j,ne,rfl,eq.symm⟩
    subst j
    exact ⟨localInj _ _ _ eq same,rfl⟩

def block (f : W → Fin n → X) (l : List W) :=
  l.flatMap fun w => (List.finRange n).map (f w)

theorem size (f : W → Fin n → X) (l : List W) :
    (block f l).length = l.length*n := by
  induction l with
  | nil => simp [block]
  | cons w l ih =>
    unfold block at *
    rw [List.flatMap_cons,List.length_append,ih]
    simp [Nat.add_mul,Nat.add_comm]

theorem bound (word : W → B) (v : W → Fin n → Fin n) (z : W → Fin n → Q)
    (localInj : ∀ w u i, z w i = z u i → word w = word u → w=u)
    (apart : ∀ w u i j, z w i = z u j → word w ≠ word u → i=j ∧ v w i ≠ v u j)
    (witnesses : List W) (codes : List Q) (pos : 0 < n) (nd : witnesses.Nodup)
    (reach : ∀ w i, z w i ∈ codes) : witnesses.length ≤ codes.length := by
  obtain ⟨c,h⟩ := charge word v z localInj apart
  let f (w : W) (i : Fin n) := (z w i,c w i)
  let g (q : Q) (i : Fin n) := (q,i)
  have distinct : (block f witnesses).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro w _
      apply List.pairwise_map.mpr
      apply (List.nodup_finRange n).imp
      intro i j ne eq
      exact ne (h w w i j (Prod.mk.inj eq).1 (Prod.mk.inj eq).2).2
    · apply nd.imp
      intro w u ne a ha b hb eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      exact ne (h w u i j (Prod.mk.inj eq).1 (Prod.mk.inj eq).2).1
  have sub : block f witnesses ⊆ block g codes := by
    intro a ha
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    exact List.mem_flatMap.mpr ⟨z w i,reach w i,
      List.mem_map.mpr ⟨c w i,List.mem_finRange _,rfl⟩⟩
  have cap := distinct.length_le_of_subset sub
  rw [size,size] at cap
  exact Nat.le_of_mul_le_mul_right cap pos

-- The strict probe only asks about the opposite bit when its own bit is set.
theorem probe (x y : Bool) (hx : x=true) :
    (Bool.xor x y = true) ↔ y=false := by
  subst x
  cases y <;> decide

-- If the two source columns meet only in a disjoint matching, a common
-- terminal quotient suffices. Neither side needs to identify the old column.
def related (R : X → X → Prop) (x y : X) := x=y ∨ R x y ∨ R y x

theorem terminal (R : X → X → Prop)
    (left : ∀ a b c, R a b → R a c → b=c)
    (right : ∀ a b c, R a c → R b c → a=b)
    (sep : ∀ a b c, R a b → R b c → False)
    (a b c : X) (h : related R a b) (k : related R b c) :
    related R a c := by
  rcases h with rfl|ab|ba
  · exact k
  · rcases k with rfl|bc|cb
    · exact Or.inr (Or.inl ab)
    · exact False.elim (sep _ _ _ ab bc)
    · exact Or.inl (right _ _ _ ab cb)
  · rcases k with rfl|bc|cb
    · exact Or.inr (Or.inr ba)
    · exact Or.inl (left _ _ _ ba bc)
    · exact False.elim (sep _ _ _ cb ba)

#print axioms index
#print axioms charge
#print axioms bound
#print axioms probe
#print axioms terminal
end Parity
