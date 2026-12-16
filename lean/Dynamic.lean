import Expressiveness

namespace Expressiveness
variable {E : Type}

/-- No conflict primitive in AKPN 2018 Def. 6.1. Only singleton firings.
    The rigidity implication only needs two locality restrictions. -/
structure Change (E : Type) where
  initial : E → E → Prop
  adds : E → E → E → Prop
  drops : E → E → E → Prop
  distinct : ∀ a c t, adds a c t → a ≠ c ∧ a ≠ t

def edgeAfter (D : Change E) (h : List E) : E → E → Prop :=
  h.foldl (fun (edge : E → E → Prop) a c t =>
     (edge c t ∧ ¬ D.drops a c t) ∨ D.adds a c t) D.initial

def ready (D : Change E) (h : List E) (t : E) :=
  t ∉ h ∧ ∀ c, edgeAfter D h c t → c ∈ h

def steps (D : Change E) (h : List E) :=
  ∀ u e v, h = u ++ e :: v → ready D u e

/-- If t is possible initially and immediately after every other event,
    no incoming dependency can ever block t. -/
theorem pair_rigidity (D : Change E) (t : E)
    (single : steps D [t]) (pair : ∀ a, a ≠ t → steps D [a,t]) :
    ∀ h, t ∉ h → ready D h t := by
  have noInit (c : E) : ¬ D.initial c t := by
    intro b
    exact List.not_mem_nil ((single [] t [] rfl).2 c b)
  have noAdd (a c : E) : ¬ D.adds a c t := by
    intro b
    obtain ⟨ne,nt⟩ := D.distinct a c t b
    have z : edgeAfter D [a] c t := Or.inr b
    have ca := (pair a nt [a] t [] rfl).2 c z
    exact ne (List.mem_singleton.mp ca).symm
  have gone : ∀ w : List E, ∀ c, ¬ edgeAfter D w.reverse c t := by
    intro w
    induction w with
    | nil => exact noInit
    | cons a w ih =>
      intro c
      rw [List.reverse_cons]
      unfold edgeAfter
      rw [List.foldl_append]
      exact fun b => Or.elim b (fun left => ih c left.1) (noAdd a c)
  intro h nt
  exact ⟨nt,fun c b => False.elim ((gone h.reverse c) (by simpa using b))⟩

/-- No such add/drop graph enforces a bound of two occurrences on a
    three-event alphabet. This applies to a superclass of the singleton rule. -/
theorem no_capacity_two (D : Change E) (a b c : E)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rep : ∀ h, steps D h ↔ h.Nodup ∧ h.length ≤ 2) : False := by
  have first : steps D [c] := (rep _).mpr (by simp)
  have pair : ∀ x, x ≠ c → steps D [x,c] := by
    intro x ne
    exact (rep _).mpr (by simp [ne])
  have endC := pair_rigidity D c first pair [a,b] (by simp [Ne.symm ac,Ne.symm bc])
  have two := (rep [a,b]).mpr (by simp [ab])
  have three : steps D [a,b,c] := by
    intro u e v eq
    match u with
    | [] => simp at eq; rw [← eq.1]; exact two [] a [b] rfl
    | [_] => simp at eq; rcases eq with ⟨rfl,rfl,_⟩; exact two [_] _ [] rfl
    | [_,_] => simp at eq; rcases eq with ⟨rfl,rfl,rfl,_⟩; exact endC
    | _::_::_::_ => simp at eq
  have bad := ((rep _).mp three).2
  simp at bad

def atMostTwo (h : List E) := h.Nodup ∧ h.length ≤ 2

theorem cap_table : ∃ T : Table E, ∀ h, atMostTwo h ↔ Runs T h := by
  have root : atMostTwo ([] : List E) := by simp [atMostTwo]
  have closed : Closed (@atMostTwo E) := by
    intro h u a
    have len := a.2
    simp at len
    exact ⟨a.1.sublist (List.sublist_append_left h u),by omega⟩
  have fr : Fresh (@atMostTwo E) := by
    intro h e valid mem
    exact (List.nodup_append.mp valid.1).2.2 e mem e (List.Mem.head []) rfl
  apply (context_realization _ root closed fr).mpr
  apply (next_iff_future _ closed).mp
  intro h k vh vk eq e
  have len : h.length = k.length := by
    have incl : ∀ (u v : List E), atMostTwo u → atMostTwo v → past u = past v →
        u.length ≤ v.length := by
      intro u v au av same
      have sub (i : E) (hi : i ∈ u) : i ∈ v := Eq.mp (congrFun same i) hi
      have hu := au.2
      match u,v with
      | [],_ => simp
      | x::_,[] => exact False.elim (List.not_mem_nil (sub x (by simp)))
      | [x],_::_ => simp
      | x::y::_,[z] =>
        have ax : x = z := List.mem_singleton.mp (sub x (by simp))
        have ay : y = z := List.mem_singleton.mp (sub y (by simp))
        exact False.elim ((List.nodup_cons.mp au.1).1 (by simp [ax,ay]))
      | _::_::_,_::_::_ => simp only [List.length_cons] at *; omega
    exact Nat.le_antisymm (incl h k vh vk eq) (incl k h vk vh eq.symm)
  have test (x : E) : (x ∈ h) = (x ∈ k) := congrFun eq x
  simp [atMostTwo,List.nodup_append,vh.1,vk.1,len,test]
end Expressiveness
