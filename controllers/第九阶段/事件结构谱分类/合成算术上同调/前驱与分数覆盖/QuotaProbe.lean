import LayerCount
namespace Spectrum.History.Counter
namespace LayerPrice

variable {V L : Type}

def miss (s : V → L → Bool) (T : List L) (i : V) :=
  (T.filter (fun t => !(s i t))).length

theorem complements (s : V → L → Bool) (T : List L) (i : V) :
    miss s T i + (T.filter (s i)).length = T.length := by
  induction T with
  | nil => simp [miss]
  | cons t T ih =>
    cases h : s i t <;> simp [miss,h] at * <;> omega

theorem reduceMiss (s : V → L → Bool) {T : List L} {i : V} {a : Nat}
    (b : T.length ≤ (T.filter (s i)).length + a) : miss s T i ≤ a := by
  have t := complements s T i
  omega

theorem unionMissing (s : V → L → Bool) (T : List L) (F : List V)
    (h : ∀ t ∈ T, ∃ i ∈ F, s i t = false) : T.length ≤ price F (miss s T) := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons t T ih =>
    have a := ih (fun l k => h l (.tail _ k))
    obtain ⟨i,k,y⟩ := h t (.head _)
    have aux : ∀ W : List V, price W (miss s T) ≤ price W (miss s (t::T)) ∧
        (i ∈ W → price W (miss s T) < price W (miss s (t::T))) := by
      intro W
      induction W with
      | nil => simp [price]
      | cons j W z =>
        have w : miss s T j ≤ miss s (t::T) j := by
          cases u : s j t <;> simp [miss,u]
        have d : miss s T i < miss s (t::T) i := by simp [miss,y]
        change price W (miss s T) ≤ _ ∧ _ at z
        have e := z.1
        constructor
        · exact Nat.add_le_add w e
        · intro p
          rcases List.mem_cons.mp p with g|g
          · subst j
            exact Nat.add_lt_add_of_lt_of_le d e
          · exact Nat.add_lt_add_of_le_of_lt w (z.2 g)
    exact Nat.lt_of_le_of_lt a ((aux F).2 k)

theorem allAtOnce (s : V → L → Bool) (T : List L) (F : List V)
    (h : price F (miss s T) < T.length) :
    ∃ t ∈ T, ∀ i ∈ F, s i t = true := by
  apply Classical.byContradiction
  intro q
  have p := unionMissing s T F (by
    intro t a
    apply Classical.byContradiction
    intro z
    apply q
    refine ⟨t,a,?_⟩
    intro i e
    cases w : s i t with
    | true => rfl
    | false => exact (z ⟨i,e,w⟩).elim)
  omega

theorem highPrice (F : List V) (s : V → L → Bool) (T : List L) (a : Nat)
    (h : ∀ i ∈ F, T.length ≤ (T.filter (s i)).length + a) :
    price F (miss s T) ≤ F.length*a := by
  induction F with
  | nil => simp [price]
  | cons i F ih =>
    have d := reduceMiss s (h i (.head _))
    have z := ih (fun j t => h j (.tail i t))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add d z

/-- Even when only a finite obstruction basis of arity w is known,
    all the vertices of high quota that were not paid for form a face. -/
theorem highDemand (s : V → L → Bool) (T : List L) (F : V → Prop)
    (a w : Nat) (large : w*a < T.length)
    (loads : ∀ i, F i → T.length ≤ (T.filter (s i)).length + a)
    (edges : List (List V)) (arity : ∀ e ∈ edges, e.length ≤ w)
    (legal : ∀ t ∈ T, ∀ e ∈ edges, ¬ ∀ i ∈ e, s i t = true) :
    ∀ e ∈ edges, ¬ ∀ i ∈ e, F i := by
  intro e m v
  have h := highPrice e s T a (fun i z => loads i (v i z))
  have d := Nat.mul_le_mul_right a (arity e m)
  obtain ⟨t,g,q⟩ := allAtOnce s T e (Nat.lt_of_le_of_lt (Nat.le_trans h d) large)
  exact legal t g e m q

end LayerPrice
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LayerPrice.complements
#print axioms Spectrum.History.Counter.LayerPrice.reduceMiss
#print axioms Spectrum.History.Counter.LayerPrice.unionMissing
#print axioms Spectrum.History.Counter.LayerPrice.allAtOnce
#print axioms Spectrum.History.Counter.LayerPrice.highPrice
#print axioms Spectrum.History.Counter.LayerPrice.highDemand
