import Std

namespace Deferred
open Classical

variable {Q J B : Type}

/-- A collection of binary probes realizes every word. Equal finite
budgets make its decoder injective, even if histories are not confluent. -/
theorem saturated (codes : List Q) (words : List B) (read : Q → B)
    (all : ∀ q, q ∈ codes) (nd : words.Nodup)
    (budget : codes.length ≤ words.length) (onto : ∀ b, ∃ q, read q = b) :
    ∀ q r, read q = read r → q = r := by
  let pick : B → Q := fun b => choose (onto b)
  have ok (b : B) : read (pick b) = b := choose_spec (onto b)
  have clean : (words.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp
    intro x y ne eq
    apply ne
    rw [← ok x,eq,ok]
  have rep (q : Q) : pick (read q) = q := by
    apply Classical.byContradiction
    intro h
    have add : (q :: words.map pick).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_,clean⟩
      intro mem
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
      exact h (by rw [ok])
    have count := add.length_le_of_subset (l₂:=codes) (fun {a} _ => all a)
    simp only [List.length_cons,List.length_map] at count
    omega
  intro q r eq
  exact (rep q).symm.trans ((congrArg pick eq).trans (rep r))

inductive Test where
  | left | right | probe
  deriving DecidableEq

/-- A left choice with a fresh rejecting head can be extended in two
ways to force both outcomes of the terminal probe. Whichever tests are
used at other sites, their answers are unchanged. -/
structure Decoder (J Q : Type) where
  ask : J → Test → Q → Bool
  bij : ∀ menus : J → Test, ∀ q r, (∀ i, ask i (menus i) q = ask i (menus i) r) → q = r
  onto : ∀ (menus : J → Test) (bits : J → Bool), ∃ q, ∀ i, ask i (menus i) q = bits i
  exit : J → Bool → Q → Q
  force : ∀ i q z, ask i .left q = false → ask i .probe (exit i z q) = z
  keep : ∀ i q z, ask i .left q = false → ∀ j, j ≠ i → ∀ t,
    ask j t (exit i z q) = ask j t q

variable (G : Decoder J Q)
open Test

theorem sameLine (i : J) (q r : Q)
    (agree : ∀ j, j ≠ i → G.ask j probe q = G.ask j probe r) :
    ∀ j, j ≠ i → ∀ t, G.ask j t q = G.ask j t r := by
  obtain ⟨p,h⟩ := G.onto (fun j => if j=i then left else probe)
    (fun j => if j=i then false else G.ask j probe q)
  have a : G.ask i left p = false := by simpa using h i
  have matchQ (s : Q) (k : ∀ j, j ≠ i → G.ask j probe q = G.ask j probe s) :
      G.exit i (G.ask i probe s) p = s := by
    apply G.bij (fun _ => probe)
    intro j
    by_cases e : j=i
    · subst j
      exact G.force _ _ _ a
    rw [G.keep _ _ _ a j e]
    exact (by simpa [e] using h j : G.ask j probe p = G.ask j probe q).trans (k j e)
  intro j ne t
  have u (s : Q) (k : ∀ j, j ≠ i → G.ask j probe q = G.ask j probe s) :
      G.ask j t s = G.ask j t p := by
    exact (congrArg (G.ask j t) (matchQ s k)).symm.trans (G.keep _ _ _ a j ne t)
  exact (u q (fun _ _ => rfl)).trans (u r agree).symm

/-- Use the other axes one at a time to show that each local test is a
function of just its own terminal answer. -/
theorem coordinate (i : J) (t : Test) (q r : Q)
    (eq : G.ask i probe q = G.ask i probe r)
    (order : List J) (covers : ∀ j, j ∈ order) :
    G.ask i t q = G.ask i t r := by
  suffices small : ∀ (xs : List J) (u : Q), G.ask i probe q = G.ask i probe u →
      (∀ j, j ∉ xs → G.ask j probe q = G.ask j probe u) →
      G.ask i t q = G.ask i t u from
    small order r eq (fun j h => False.elim (h (covers j)))
  intro xs
  induction xs with
  | nil =>
    intro u _ h
    have e := G.bij (fun _ => probe) q u (fun j => h j (by simp))
    rw [e]
  | cons a xs ih =>
    intro u hi h
    by_cases ia : i=a
    · subst a
      apply ih u hi
      intro j mem
      by_cases ji : j=i
      · exact ji.symm ▸ hi
      · exact h j (by simp [ji,mem])
    obtain ⟨v,hv⟩ := G.onto (fun _ => probe) (fun j => if j=a then G.ask j probe q else G.ask j probe u)
    have vi : G.ask i probe q = G.ask i probe v := by simpa [ia,←hi] using (hv i).symm
    have step : G.ask i t v = G.ask i t u := by
      apply sameLine G a v u _ i ia t
      intro j neq
      simpa [neq] using hv j
    refine (ih v vi ?_).trans step
    intro j mem
    by_cases ja : j=a
    · simpa [ja] using (hv j).symm
    · rw [h j (by simp [ja,mem])]
      simpa [ja] using (hv j).symm

/-- Shared code coordinates are bits. Gates, however, can still inspect
the entire code on update. The function out i is completely arbitrary. -/
noncomputable def put {T : Type} (a : J → T) (i : J) (x : T) : J → T :=
    fun j => if j=i then x else a j

@[simp] theorem same {T : Type} (a : J → T) (i : J) (x : T) :
    put a i x i = x := by simp [put]

theorem other {T : Type} (a : J → T) (i : J) (x : T) (j : J) (h : j≠i) :
    put a i x j = a j := by simp [put,h]

inductive Phase where
  | waiting | chosen | reserve | done
  deriving DecidableEq
open Phase

/-- For a fixed final right choice z, Reach z h q means that the
prefixes specified by h can jointly reach the code with probe vector q.
reserve is the right prefix at whichever of its two stages gives base. -/
structure Script (J : Type) where
  base : J → Bool
  out : J → (J → Bool) → Bool
  Reach : (J → Bool) → (J → Phase) → (J → Bool) → Prop
  start : ∀ z (d : J → Bool),
    Reach z (fun i => if d i then reserve else waiting) base
  finishR : ∀ z h q i, Reach z h q → h i = reserve →
    Reach z (put h i done) (put q i (out i q))
  chooseL : ∀ z h q i, Reach z h q → h i = waiting →
    Reach z (put h i chosen) (put q i (!(base i)))
  finishL : ∀ z h q i, Reach z h q → (h i = waiting ∨ h i = chosen) →
    Reach z (put h i done) (put q i (z i))

variable (S : Script J)

noncomputable def drive : List J → (J → Bool) → (J → Bool)
  | [],q => q
  | i::tail,q => drive tail (put q i (S.out i q))

def fresh (b : Bool) : Phase := if b then reserve else waiting
def poised (b : Bool) (h : Phase) : Prop :=
    if b then h=done else h=waiting ∨ h=chosen

theorem stage (z d : J → Bool) (h : J → Phase) (q : J → Bool) (i : J)
    (r : S.Reach z h q) (hi : h i = fresh (d i)) (qi : q i = S.base i) :
    ∃ k, S.Reach z k (put q i (S.out i q)) ∧
      poised (d i) (k i) ∧ ∀ j, j ≠ i → k j = h j := by
  cases di : d i
  · have wait : h i = waiting := by simpa [fresh,di] using hi
    by_cases e : S.out i q = S.base i
    · have sameQ : put q i (S.out i q) = q := by
        funext j
        by_cases ji : j=i
        · subst j
          simp [qi,e]
        · exact other _ _ _ _ ji
      rw [sameQ]
      exact ⟨h,r,by simp [poised,wait],fun _ _ => rfl⟩
    · rw [Bool.eq_not_of_ne e]
      exact ⟨_,S.chooseL z h q i r wait,by simp [poised],fun j he => other _ _ _ _ he⟩
  · have right : h i = reserve := by simpa [fresh,di] using hi
    exact ⟨_,S.finishR z h q i r right,by simp [poised],fun j he => other _ _ _ _ he⟩

theorem prepare (z d : J → Bool) (xs : List J) (nd : xs.Nodup)
    (h : J → Phase) (q : J → Bool) (r : S.Reach z h q)
    (pending : ∀ i ∈ xs, h i = fresh (d i) ∧ q i = S.base i) :
    ∃ k, S.Reach z k (drive S xs q) ∧
      (∀ i ∈ xs, poised (d i) (k i)) ∧ (∀ j, j ∉ xs → k j = h j) := by
  induction xs generalizing h q with
  | nil => exact ⟨h,r,by simp,fun _ _ => rfl⟩
  | cons i xs ih =>
    have clean := List.nodup_cons.mp nd
    obtain ⟨hi,qi⟩ := pending i (by simp)
    obtain ⟨h',r',head,fix⟩ := stage S z d h q i r hi qi
    have next (j : J) (mem : j ∈ xs) :
        h' j = fresh (d j) ∧ put q i (S.out i q) j = S.base j := by
      have ne : j ≠ i := fun eq => clean.1 (eq ▸ mem)
      rw [fix _ ne,other _ _ _ _ ne]
      exact pending j (by simp [mem])
    obtain ⟨k,rk,p,f⟩ := ih clean.2 h' _ r' next
    refine ⟨k,rk,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with eq | mem
      · subst j
        rw [f i clean.1]
        exact head
      · exact p j mem
    · intro j ne
      simp only [List.mem_cons,not_or] at ne
      exact (f j ne.2).trans (fix j ne.1)

theorem complete (z target : J → Bool) (xs : List J)
    (h : J → Phase) (q : J → Bool) (r : S.Reach z h q)
    (ok : ∀ i, (h i = done ∧ q i = target i) ∨
        (i ∈ xs ∧ (h i = waiting ∨ h i = chosen) ∧ z i = target i)) :
    S.Reach z (fun _ => done) target := by
  induction xs generalizing h q with
  | nil =>
    have endState (i : J) : h i = done ∧ q i = target i := by simpa using ok i
    have he : h = fun _ => done := funext fun i => (endState i).1
    have qe : q = target := funext fun i => (endState i).2
    rw [he,qe] at r
    exact r
  | cons i xs ih =>
    rcases ok i with good | need
    · apply ih h q r
      intro j
      by_cases ji : j=i
      · subst j
        exact Or.inl good
      · simpa [ji] using ok j
    · apply ih _ _ (S.finishL _ _ _ i r need.2.1)
      intro j
      by_cases ji : j=i
      · subst j
        exact Or.inl (by simp [need.2.2])
      · rw [other _ _ _ _ ji,other _ _ _ _ ji]
        simpa [ji] using ok j

/-- A common terminal configuration realizes all binary probe vectors.
Each component can use a different orientation, and the shared-code
answer on the unforced branch may depend on every coordinate. -/
theorem fullWidth (xs : List J) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    ∃ z, ∀ target, S.Reach z (fun _ => done) target := by
  let pivot := drive S xs S.base
  let z : J → Bool := fun i => !(pivot i)
  refine ⟨z,?_⟩
  intro target
  let d : J → Bool := fun i => decide (target i = pivot i)
  obtain ⟨h,r,p,_⟩ := prepare S z d xs nd _ _ (S.start z d) (fun _ _ => ⟨rfl,rfl⟩)
  apply complete S z target xs h pivot r
  intro i
  have property := p i (all i)
  by_cases e : target i = pivot i
  · exact Or.inl ⟨by simpa [poised,d,e] using property,e.symm⟩
  · exact Or.inr ⟨all i,by simpa [poised,d,e] using property,(Bool.eq_not_of_ne e).symm⟩

#print axioms saturated
#print axioms sameLine
#print axioms coordinate
#print axioms fullWidth
end Deferred
