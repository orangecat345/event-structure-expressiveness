import FullFan
namespace WM.Taps
open scoped Classical
variable {J : Type}

noncomputable def blank (a : J → Bool) : Bool := decide (∀ i, a i=false)

def charge (r : Rows J) (i : J) : Nat := max 1 (r.countP (fun x=> x i))

noncomputable def price (keys : List J) (r : Rows J) : Nat :=
  keys.length+r.length + r.countP blank + (keys.map (charge r)).sum

theorem perm_charge (keys : List J) {r t : Rows J} (a : r.Perm t) :
    price keys r=price keys t := by
  have g : charge r=charge t := by
    funext i;unfold charge;rw [a.countP_eq]
  unfold price
  rw [g,a.length_eq,a.countP_eq]

theorem one_charge {r t : Rows J} {k : Nat} (pos : 0<k) (e : equal k r t) :
    charge r=charge t := by
  funext i
  have u:=sameSize e
  have h:=e [i] (by simp;omega)
  have plus (z : Rows J) : z.countP (fun x=> x i)+z.countP (absent [i])=z.length := by
    have r:=complementary z [] i
    have all (w : Rows J) : w.countP (absent [])=w.length :=
      List.countP_eq_length.mpr (fun _ _=>rfl)
    rw [all,all,←List.countP_eq_length_filter] at r
    exact r
  unfold charge
  have a:=plus r
  have b:=plus t
  omega

theorem positive_price (keys : List J) {r t : Rows J}
    (a : ∀ x∈r, ∃ j, x j=true) (b : ∀ x∈t, ∃ j, x j=true) (e : equal 1 r t) :
    price keys r=price keys t := by
  have none (z : Rows J) (ok : ∀ x∈z, ∃ j, x j=true) : z.countP blank=0 := by
    apply List.countP_eq_zero.mpr
    intro x g
    obtain ⟨i,h⟩:=ok x g
    simp [blank]
    exact ⟨i,h⟩
  unfold price
  rw [none _ a,none _ b,sameSize e,one_charge (by decide) e]

def prices (n m u k : Nat) (keys : List (Fin n)) :=
  ∀ r t, feasible n m 0 u r → feasible n m 0 u t → equal k r t → price keys r=price keys t

/-- With unrestricted empty rows, learning even the total wiring cost
    takes the full worst-case number of simultaneous probes. -/
theorem price_classification (n m u k : Nat) (keys : List (Fin n)) :
    prices n m u k keys ↔ m<2^k ∨ n≤k ∨ u≤k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    have bound : k+1+0≤n:=by omega
    let fill := fun _:Nat => false
    let pad := List.replicate (m-2^k) fill
    let code := choose (n:=n) (k+1) 0
    let r := fun b=> (family k b ++ pad).map code
    have allowed (b : Bool) : feasible n m 0 u (r b) := by
      refine ⟨?_,lower bound (by omega) _,widen (upper bound (by omega) _) (by omega)⟩
      simp [r,pad,size]
      omega
    have e : equal k (r false) (r true) := by
      intro s le
      have w:=listens n k 0 s le
      simp only [r,List.map_append,List.countP_append]
      exact congrArg (fun x=>x + (pad.map code).countP (absent s)) w
    have g : charge (r false)=charge (r true) := by
      by_cases small : 0<k
      · exact one_charge small e
      have empty (i : Fin n) : code fill i=false := by
        unfold code fill choose
        split <;> rfl
      have single (b : Bool) (i : Fin n) : charge (r b) i=1 := by
        have count : (family k b).length=1 := by simp [size,show k=0 by omega]
        have a:= List.countP_le_length (l:=(family k b).map code) (p:=fun x=>x i)
        rw [List.length_map,count] at a
        simp only [r,charge,List.map_append,List.countP_append,pad,List.map_replicate,
          List.countP_replicate,empty,Bool.false_eq_true,ite_false]
        omega
      funext i
      rw [single,single]
    have pos : 0 < ((family k false).map code).countP blank := by
      apply List.countP_pos_iff.mpr
      refine ⟨code fill,List.mem_map.mpr ⟨fill,zeroMem k,rfl⟩,?_⟩
      simp only [blank,decide_eq_true_eq]
      intro i;unfold code fill choose;split <;> rfl
    have nil : ((family k true).map code).countP blank=0 := by
      apply List.countP_eq_zero.mpr
      intro x hx val
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      obtain ⟨i,t,z⟩:=oddMem ha
      simp only [blank,decide_eq_true_eq] at val
      have q:=val (⟨i,by omega⟩ : Fin n)
      simp [code,choose,show i<k+1 by omega,z] at q
    have p:=h _ _ (allowed false) (allowed true) e
    rw [price,price,g,sameSize e] at p
    simp only [r,List.map_append,List.countP_append] at p
    omega
  · intro h r t a b e
    exact perm_charge keys ((classification n m 0 u k (Nat.zero_le _)).mpr h _ _ a b e)

end WM.Taps
#print axioms WM.Taps.one_charge
#print axioms WM.Taps.positive_price
#print axioms WM.Taps.price_classification

