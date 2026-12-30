import PairTaps
namespace WM.Taps
open scoped Classical
variable {J : Type}

theorem widen {r : Rows J} {a b : Nat} (h : thin a r) (g : a≤b) : thin b r := by
  intro x hx
  obtain ⟨w,u,v⟩:=h x hx
  exact ⟨w,Nat.le_trans u g,v⟩

def feasible (n m l u : Nat) (r : Rows (Fin n)) :=
  r.length=m ∧ thin (n-l) r ∧ thin u (r.map invert)

def determines (n m l u k : Nat) :=
  ∀ r t, feasible n m l u r → feasible n m l u t → equal k r t → r.Perm t

/-- Exact query arity, with multiplicity, a minimum number of late
    registrations per return, and a maximum number of late registrations. -/
theorem classification (n m l u k : Nat) (lu : l≤u) :
    determines n m l u k ↔ m<2^k ∨ n-l≤k ∨ u≤k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    have bound : k+1+l≤n:=by omega
    have ur : max (k+1) l≤u:=by omega
    let pad := List.replicate (m-2^k) (fun _:Nat => false)
    let code := choose (n:=n) (k+1) l
    let r := fun b=> (family k b ++ pad).map code
    have allowed (b : Bool) : feasible n m l u (r b) := by
      refine ⟨?_,lower bound (by omega) _,widen (upper bound (by omega) _) ur⟩
      simp [r,pad,size]
      omega
    have eq : equal k (r false) (r true) := by
      intro s le
      have w:=listens n k l s le
      simp only [r,List.map_append,List.countP_append]
      exact congrArg (fun x=>x + (pad.map code).countP (absent s)) w
    have w:=h _ _ (allowed false) (allowed true) eq
    simp only [r,List.map_append,List.perm_append_right_iff] at w
    exact different bound rfl w
  · intro b r t a c eq
    apply recover eq
    rcases b with x|x|x
    · exact .inl (by rw [a.1];exact x)
    · exact .inr (.inl ⟨widen a.2.1 x,widen c.2.1 x⟩)
    · exact .inr (.inr ⟨widen a.2.2 x,widen c.2.2 x⟩)

end WM.Taps
#print axioms WM.Taps.classification

