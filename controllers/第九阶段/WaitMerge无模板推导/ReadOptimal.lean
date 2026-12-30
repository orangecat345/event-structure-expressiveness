import ReadRigid
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

open scoped Classical

def observe (loc : A n → Fin m) (x : Word m) : Code (Fin n) := fun a => x (loc a)
theorem observeFlip (loc : A n → Fin m) (inj : Function.Injective loc)
    (x : Word m) (a : A n) :
    observe loc (flip (loc a) x) = toggle (observe loc x) a := by
  funext b
  by_cases h : b=a
  · simp [observe,toggle,h]
  · have ne : loc b≠loc a := fun eq => h (inj eq)
    simp [observe,toggle,Cube.flip,h,ne]

noncomputable def uses (e : Word n) : A n → List (A n)
  | .input i => [.input i,if e i then .post else .back]
  | .post => .post :: (if ∀ i, e i=true then [.back] else []) ++
                       (List.finRange n).map .input
  | .back => [.back,.post]

theorem usesND (e : Word n) (a : A n) : (uses e a).Nodup := by
  cases a with
  | input i => simp only [uses];split <;> simp
  | back => simp [uses]
  | post =>
    have nd := mapND (f:=Act.input) (fun _ _ h => Act.input.inj h) (List.nodup_finRange n)
    simp only [uses]
    split <;> simp [nd]

theorem usesSizeI (e : Word n) (i : Fin n) : (uses e (.input i)).length=2 := by
  simp [uses]
theorem usesSizeB (e : Word n) : (uses e .back).length=2 := by simp [uses]
theorem usesSizeF (e : Word n) : (uses e .post).length=n+1+premium e := by
  simp only [uses,premium]
  split <;> simp <;> omega

def formula (e : Word n) (x : Code (Fin n)) : A n → Prop
  | .input i => x (.input i) = x (if e i then .post else .back)
  | .post => (∀ i, x (.input i) ≠ x .post) ∧ ((∀ i, e i=true) → x .back=x .post)
  | .back => x .back≠x .post

theorem implements {x : Code (Fin n)} (ok : Valid e (unpack x)) (a : A n) :
    formula e x a ↔ Enabled e (unpack x) a := by
  cases a with
  | input i =>
    have v:=ok i
    cases l : e i <;> cases p : x (.input i) <;> cases b : x .back <;> cases q : x .post <;>
      simp [formula,Enabled,unpack,l,p,b,q] at v ⊢
  | back => simp [formula,Enabled,unpack]
  | post =>
    have t : ∀ a b : Bool, (a ^^ b) = true ↔ a≠b := by decide
    have f : ∀ a b : Bool, (a ^^ b) = false ↔ a=b := by decide
    simp only [formula,Enabled,unpack,t,f]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨h,?_⟩
      by_cases eq : x .back=x .post
      · exact eq
      have same : ∀ i, e i=true := fun i => ok i (by simp [unpack,eq]) (by simp [unpack,h i])
      exact k same
    · exact fun h => ⟨h.1,fun _ => h.2⟩

theorem definedBy {x y : Code (Fin n)} (a : A n)
    (eq : ∀ b ∈ uses e a, x b = y b) : formula e x a ↔ formula e y a := by
  cases a with
  | input i =>
    rw [formula,formula,eq (.input i) (by simp [uses]),
      eq (if e i then .post else .back) (by simp [uses])]
  | back => rw [formula,formula,eq .back (by simp [uses]),eq .post (by simp [uses])]
  | post =>
    have pi : ∀ i, x (.input i) = y (.input i) := fun i =>
      eq _ (by simp [uses,List.mem_finRange])
    have back : (∀ i, e i=true) → x .back=y .back := fun h => eq _ (by simp [uses,h])
    simp only [formula,pi,eq .post (by simp [uses])]
    by_cases h : ∀ i, e i=true
    · rw [back h]
    · simp [h]

def layout : A n → Fin (n+2)
  | .back => 0
  | .post => (0 : Fin (n+1)).succ
  | .input i => i.succ.succ

theorem placed (n : Nat) : Function.Injective (layout (n:=n)) := by
  intro a b eq
  cases a <;> cases b <;>
    simp only [layout,Fin.succ_inj,Fin.succ_ne_zero] at eq <;> grind

noncomputable def optimalMachine (e : Word n) : Machine e (Word (n+2)) where
  live s x := Valid e s ∧ s=unpack (observe layout x)
  root := fun _ => false
  init := ⟨by simp [Valid,empty,free],rfl⟩
  valid h := h.1
  allow x a := formula e (observe layout x) a
  correct := by rintro _ _ ⟨ok,rfl⟩ a;exact implements ok a
  update x a := flip (layout a) x
  move := by
    rintro _ x a ⟨ok,rfl⟩ legal
    refine ⟨closed ok legal,?_⟩
    rw [observeFlip layout (placed n),toggle_step _ _ e legal]

noncomputable def optimal (e : Word n) : Device e (optimalMachine e) where
  gate a x := decide (formula e (observe layout x) a)
  right := by
    intro s x live a
    rw [decide_eq_true_eq]
    exact (optimalMachine e).correct live a
  pins a := (uses e a).map layout
  distinct a := mapND (placed n) (usesND e a)
  localEq := by
    intro a x y eq
    apply decide_eq_decide.mpr
    exact definedBy a fun b hb => eq (layout b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  dir _ a := layout a
  step _ _ := rfl

theorem attained (e : Word n) : bill (optimal e) = minimum e := by
  apply fromTight
  constructor
  · intro i
    change ((uses e (.input i)).map layout).length=2
    rw [List.length_map,usesSizeI]
  · change ((uses e .back).map layout).length=2
    rw [List.length_map,usesSizeB]
  · change ((uses e .post).map layout).length=_
    rw [List.length_map,usesSizeF]

end WM.Read
#print axioms WM.Read.attained
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

open scoped Classical
variable (g : Gap D)

theorem includes (t : Tight D) (hn : 0<n) (a : A n) :
    (uses e a).map (location g) ⊆ D.pins a := by
  intro c hc
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hc
  cases a with
  | input i =>
    cases l : e i with
    | true =>
      simp [uses,l] at hb
      rcases hb with rfl|rfl
      · exact g.pi i
      · exact g.ri l
    | false =>
      simp [uses,l] at hb
      rcases hb with rfl|rfl
      · exact g.pi i
      · exact g.ai l
  | back =>
    simp [uses] at hb
    rcases hb with rfl|rfl
    · exact g.ab
    · exact g.rb
  | post =>
    have sub : ∀ i, g.p i ∈ D.pins .post := by
      intro i
      rw [←inputFixed g t (byLast D i).before (Last.ready (i:=i))]
      exact (byLast D i).wf
    simp only [uses,List.mem_append,List.mem_cons,List.mem_map] at hb
    rcases hb with (rfl|h)|⟨i,_,rfl⟩
    · exact g.rf
    · split at h
      · rename_i all
        have eq := List.mem_singleton.mp h
        rw [eq]
        exact (allBack all hn t.sb).2 g.ab
      · contradiction
    · exact sub i

theorem pinExact (t : Tight D) (hn : 0<n) (a : A n) (c : Fin m) :
    c ∈ D.pins a ↔ c ∈ (uses e a).map (location g) := by
  refine ⟨?_,fun h => includes g t hn a h⟩
  intro h
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_cons.mpr ⟨no,mapND (locInj g t hn) (usesND e a)⟩
  have le:=nd.length_le_of_subset (List.cons_subset.mpr ⟨h,includes g t hn a⟩)
  rw [List.length_cons,List.length_map] at le
  cases a with
  | input i => rw [usesSizeI,show (D.pins (.input i)).length=2 from t.good i] at le;omega
  | back => rw [usesSizeB,show (D.pins .back).length=2 from t.sb] at le;omega
  | post => rw [usesSizeF,t.sf] at le;omega

inductive Trace (M : Machine e (Word m)) : State (Fin n) → Word m → Prop where
  | start : Trace M empty M.root
  | step {s x a} : Trace M s x → Enabled e s a → Trace M (next s a) (M.update x a)

def phase (loc : A n → Fin m) (reset x : Word m) : Code (Fin n) :=
  fun j => x (loc j) ^^ reset (loc j)

theorem recover (t : Tight D) (hn : 0<n) {s x} (path : Trace M s x) :
    M.live s x ∧ unpack (phase (location g) M.root x)=s ∧
      ∀ c, (∀ a, location g a≠c) → x c=M.root c := by
  induction path with
  | start =>
    refine ⟨M.init,?_,fun _ _ => rfl⟩
    simp [unpack,phase,empty,free]
  | @step s x a _ ok ih =>
    have step := D.step ih.1 ok
    rw [individual g t hn ih.1 ok] at step
    have law : phase (location g) M.root (M.update x a)=toggle (phase (location g) M.root x) a := by
      funext b
      by_cases h : b=a
      · subst b; rw [step];simp [phase,toggle]
      · have ne : location g b≠location g a := fun eq => h (locInj g t hn eq)
        simp [phase,toggle,step,h,away ne]
    refine ⟨M.move ih.1 ok,?_,?_⟩
    · rw [law,toggle_step _ _ e (by rw [ih.2.1];exact ok),ih.2.1]
    · intro c out
      rw [step,away (out a).symm,ih.2.2 c out]

noncomputable def openAll (e : Word n) := decide (∀ i, e i=true)

/-- Equality of the global guard cost forces physical writers, reset-
    normalized phases, every pin and the Muller relation, simultaneously. -/
theorem classification (D : Device e M) (hn : 0<n) :
    bill (optimal e) = minimum e ∧
    minimum e ≤ bill D ∧
    (bill D = minimum e →
      ∃ loc : A n → Fin m, Function.Injective loc ∧
      (∀ s x a, M.live s x → Enabled e s a → M.update x a = flip (loc a) x) ∧
      (∀ a c, c ∈ D.pins a ↔ c ∈ (uses e a).map loc) ∧
      ∀ s x, Trace M s x →
        unpack (phase loc M.root x) = s ∧
        (∀ c, (∀ a, loc a≠c) → x c=M.root c) ∧
        (D.gate .post x = true ↔
         muller (openAll e) (phase loc M.root x) ≠ phase loc M.root x .post)) := by
  refine ⟨attained e,(budget D hn).1,?_⟩
  intro best
  have t:=(budget D hn).2 (by rw [best];exact Nat.le_refl _)
  let z:=(byLast D ⟨0,hn⟩).gap
  refine ⟨location z,locInj z t hn,?_,pinExact z t hn,?_⟩
  · intro s x a l ok
    rw [D.step l ok,individual z t hn l ok]
  intro s x path
  obtain ⟨live,h,off⟩:=recover z t hn path
  refine ⟨h,off,?_⟩
  rw [D.right live,flip_iff,h,Enabled]
  have valid := M.valid live
  constructor
  · exact fun k => ⟨k.1,fun _ => k.2⟩
  · rintro ⟨full',test⟩
    refine ⟨full',?_⟩
    cases b : s.busy with
    | false => rfl
    | true =>
      have all : ∀ i, e i=true := fun i => valid i b (full' i)
      exact b.symm.trans (test (by simp [openAll,all]))

end WM.Read
#print axioms WM.Read.recover
#print axioms WM.Read.classification
