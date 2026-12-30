import ForkParity
namespace Spectrum.History.Counter

namespace Fork
open scoped Classical
variable {I J : Type}

def tot (s : List I) (p : I → Nat) : Nat := (s.map p).sum

def sum2 (s : List I) (t : List J) (p : I → J → Nat) : Nat :=
  tot s (fun i => tot t (p i))

noncomputable def bit (p : Prop) : Nat := if p then 1 else 0
noncomputable def num (s : List I) (A : I → Prop) : Nat := tot s (fun i => bit (A i))

theorem tot_le (s : List I) {f g : I → Nat} (h : ∀ i, f i ≤ g i) :
    tot s f ≤ tot s g := by
  induction s with
  | nil => simp [tot]
  | cons x s ih => exact Nat.add_le_add (h x) ih

theorem row_price (t : List J) (p : Prop) (B : J → Prop) :
    tot t (fun j => cellCost (tax (¬p)) (tax (¬B j))) + 3*num t B =
      t.length*(14+tax (¬p)) := by
  induction t with
  | nil => simp [tot,num]
  | cons j t ih =>
    simp only [num,tot,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,cellCost] at *
    by_cases u : B j <;> simp [tax,bit,u] at * <;> omega

theorem total_price (s : List I) (t : List J) (A : I → Prop) (B : J → Prop) :
    sum2 s t (fun i j => cellCost (tax (¬ A i)) (tax (¬ B j)))+
      3*(num s A*t.length+s.length*num t B) = 17*(s.length*t.length) := by
  induction s with
  | nil => simp [num,tot,sum2]
  | cons i s ih =>
    have e := row_price t (A i) B
    change (tot t (fun j => cellCost (tax (¬ A i)) (tax (¬B j))) +
            sum2 s t (fun x j => cellCost (tax (¬ A x)) (tax (¬ B j)))) +
      3*((bit (A i)+num s A)*t.length+(s.length+1)*num t B) = 17*((s.length+1)*t.length)
    by_cases h : A i <;> simp [bit,tax,h,Nat.add_mul] at e ih ⊢ <;> omega

theorem area (s : List I) (t : List J) (A : I → Prop) (B : J → Prop) :
    sum2 s t (fun i j => bit (A i ∧ B j)) = num s A * num t B := by
  induction s with
  | nil => simp [sum2,num,tot]
  | cons i s ih =>
    change tot t (fun j => bit (A i ∧ B j))+
           sum2 s t (fun x j => bit (A x ∧ B j)) = (bit (A i)+num s A)*num t B
    rw [ih,Nat.add_mul]
    by_cases h : A i
    · simp [h,bit,num]
    · have zero : tot t (fun _ => 0) = 0 := by
        clear ih
        induction t <;> simp_all only [tot,List.map_cons,List.sum_cons,Nat.zero_add,
                                        List.map_nil,List.sum_nil]
      simp [bit,h,zero]

theorem totals (s : List I) (t : List J) {D : I → J → Bool}
    {C : I → J → Nat} {G : I → J → Prop} (z : Zone D C G) :
    ∃ (A : I → Prop) (B : J → Prop) (a : I → Bool) (b : J → Bool),
      (∀ i j, A i → B j → D i j = (a i ^^ b j)) ∧
      sum2 s t (fun i j => bit (G i j)) ≤ num s A * num t B ∧
      17*(s.length*t.length) ≤ sum2 s t C+3*(num s A*t.length+s.length*num t B) := by
  obtain ⟨A,B,a,b,h⟩ := z
  refine ⟨A,B,a,b,fun i j => (h i j).2.1,?_,?_⟩
  · rw [←area]
    apply tot_le
    intro i
    apply tot_le
    intro j
    by_cases u : G i j
    · obtain ⟨p,q⟩ := (h i j).1 u
      simp [bit,u,p,q]
    · simp [bit,u]
  · rw [←total_price s t A B]
    exact Nat.add_le_add (tot_le s (fun i => tot_le t (fun j => (h i j).2.2))) (Nat.le_refl _)

theorem accounting {Q : Type} (s : List I) (t : List J)
    (i₀ : I) (j₀ : J) (D : I → J → Bool)
    (T : I → J → Cube Q) (L : I → J → List Q)
    (H : ∀ i j, Local (T i j)) (S : ∀ i j, Stock (T i j) (L i j))
    (rows : ∀ i j k, Moves (T i j) (T i k) false false)
    (cols : ∀ i j k, Moves (rev (T i j)) (rev (T k j)) (D i j) (D k j)) :
    ∃ (A : I → Prop) (B : J → Prop) (a : I → Bool) (b : J → Bool),
      (∀ i j, A i → B j → D i j = (a i ^^ b j)) ∧
      sum2 s t (fun i j => bit (Good (T i j))) ≤ num s A * num t B ∧
      17*(s.length*t.length) ≤ sum2 s t (fun i j => (L i j).length)+
        3*(num s A*t.length+s.length*num t B) :=
  totals s t (cut_rectangle i₀ j₀ D T L H S rows cols)

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.tot_le
#print axioms Spectrum.History.Counter.Fork.row_price
#print axioms Spectrum.History.Counter.Fork.total_price
#print axioms Spectrum.History.Counter.Fork.area
#print axioms Spectrum.History.Counter.Fork.totals
#print axioms Spectrum.History.Counter.Fork.accounting
