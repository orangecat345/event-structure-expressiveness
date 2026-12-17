import Std
namespace Amplify
variable {C T D : Type}
def extend (out : C → T → List D) (xs : List C) (t : T) :=
  xs.flatMap fun x => (out x t).map (fun d => (x,d))

theorem disjoint (out : C → T → List D) (xs : List C) (t : T)
    (distinct : xs.Nodup) (digits : ∀ x, (out x t).Nodup) :
    (extend out xs t).Nodup := by
  induction xs with
  | nil => simp [extend]
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp distinct
    rw [extend, List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih nd,?_⟩
    · apply List.pairwise_map.mpr
      exact (digits x).imp (fun ne eq => ne (Prod.mk.inj eq).2)
    · intro p hp q hq eq
      subst q
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hq
      obtain ⟨b,_,he⟩ := List.mem_map.mp h
      exact ne ((Prod.mk.inj he).1 ▸ hy)

private theorem exchange (out : C → T → List D) (xs : List C) (ts : List T) :
    (ts.map (fun t => (extend out xs t).length)).sum =
    (xs.map (fun x => (ts.map (fun t => (out x t).length)).sum)).sum := by
  induction xs with
  | nil => induction ts <;> simp_all [extend]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction ts with
    | nil => simp
    | cons t ts h =>
      simp only [List.map_cons,List.sum_cons]
      rw [h]
      have step : (extend out (x :: xs) t).length =
          (out x t).length + (extend out xs t).length := by simp [extend]
      omega

theorem averaged (out : C → T → List D) (xs : List C) (ts : List T)
    (p : Nat) (nonempty : ts ≠ [])
    (localBound : ∀ x, p ≤ (ts.map (fun t => (out x t).length)).sum) :
    ∃ t ∈ ts, xs.length * p ≤ ts.length * (extend out xs t).length := by
  have low : xs.length * p ≤ (ts.map (fun t => (extend out xs t).length)).sum := by
    rw [exchange]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := localBound x
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
      omega
  apply Classical.byContradiction
  intro fail
  have strict : ∀ l : List T, l ≠ [] → l ⊆ ts →
      ts.length * (l.map (fun t => (extend out xs t).length)).sum <
      l.length * (xs.length * p) := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro _ sub
      have u := Nat.lt_of_not_ge (fun h => fail ⟨t,sub (by simp),h⟩)
      rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.add_mul,Nat.one_mul]
      by_cases hl : l = []
      · subst l; simpa using u
      · have v := ih hl (fun a ha => sub (by simp [ha]))
        omega
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left ts.length low))
    (strict ts nonempty (fun _ h => h))

#print axioms disjoint
#print axioms averaged
end Amplify
