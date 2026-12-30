import Std
namespace Spectrum.History.Counter

namespace Carry
set_option maxHeartbeats 750000

def Two (a b c : Prop) : Prop := (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)
def Read (p q a b c j : Nat) : Nat × Nat × Nat :=
  (a + (b+j)/p + (c+j)/q, (b+j)%p, (c+j)%q)

theorem quotient {p x y j k : Nat} (hx : x < p) (_hy : y < p) (jk : j ≤ k)
    (eq : (x+j)%p = (y+k)%p) :
    (x+j)/p ≤ (y+k)/p ∧ (j < k → x ≤ y → (x+j)/p < (y+k)/p) := by
  have f := Nat.mod_add_div (x+j) p
  have g := Nat.mod_add_div (y+k) p
  constructor
  · apply Nat.le_of_not_lt
    intro h
    have t := Nat.mul_le_mul_left p (show (y+k)/p+1 ≤ (x+j)/p by omega)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  · intro hxy he
    apply Nat.lt_of_not_ge
    intro t
    have s := Nat.mul_le_mul_left p t
    omega

theorem same_layer {p q a b c x y z j : Nat}
    (hb : b < p) (hc : c < q) (hy : y < p) (hz : z < q)
    (eq : Read p q a b c j = Read p q x y z j) :
    a = x ∧ b = y ∧ c = z := by
  simp only [Read,Prod.mk.injEq] at eq
  have bp := Nat.le_antisymm (quotient hb hy (Nat.le_refl j) eq.2.1).1
    (quotient hy hb (Nat.le_refl j) eq.2.1.symm).1
  have cq := Nat.le_antisymm (quotient hc hz (Nat.le_refl j) eq.2.2).1
    (quotient hz hc (Nat.le_refl j) eq.2.2.symm).1
  have u := Nat.mod_add_div (b+j) p
  have v := Nat.mod_add_div (c+j) q
  rw [bp, eq.2.1,Nat.mod_add_div] at u
  rw [cq, eq.2.2,Nat.mod_add_div] at v
  omega

/-- Any distinct layers which read the same code have compatible residual
    unions. All identical pending names can be removed on the two sides. -/
theorem different_layers {p q a b c x y z j k : Nat} (ha : a ≤ 1)
    (hb : b < p) (hc : c < q) (hy : y < p) (hz : z < q) (hj : j < k)
    (eq : Read p q a b c j = Read p q x y z k) :
    Two (a>x) (b>y) (c>z) := by
  simp only [Read,Prod.mk.injEq] at eq
  obtain ⟨h,u⟩ := quotient hb hy (Nat.le_of_lt hj) eq.2.1
  obtain ⟨t,v⟩ := quotient hc hz (Nat.le_of_lt hj) eq.2.2
  specialize u hj
  specialize v hj
  unfold Two
  omega

theorem wrap {p : Nat} (hp : 0 < p) (j : Nat) :
    (p-1+(j+1))%p = j%p ∧ (p-1+(j+1))/p = j/p+1 := by
  have e : p-1+(j+1) = j+p*1 := by omega
  rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]
  exact ⟨rfl,rfl⟩

/-- A covered vector can always be moved up a layer with exactly the same readout. -/
theorem next_layer {p q a b c : Nat} (hp : 0<p) (hq : 0<q) (ha : a ≤ 1)
    (hb : b<p) (hc : c<q) (cover : Two (a>0) (b>0) (c>0)) (j : Nat) :
    ∃ x y z, x≤1 ∧ y<p ∧ z<q ∧ Read p q a b c j = Read p q x y z (j+1) := by
  unfold Two at cover
  by_cases B : b = 0
  · subst b
    refine ⟨0,p-1,c-1,by omega,by omega,by omega,?_⟩
    have hc' : c-1+(j+1)=c+j := by omega
    simp only [Read,Prod.mk.injEq,Nat.zero_add,hc',(wrap hp j).1,(wrap hp j).2]
    simp [show a=1 by omega, Nat.add_comm,Nat.add_left_comm]
  by_cases C : c = 0
  · subst c
    refine ⟨0,b-1,q-1,by omega,by omega,by omega,?_⟩
    have hb' : b-1+(j+1)=b+j := by omega
    simp only [Read,Prod.mk.injEq,Nat.zero_add,hb',(wrap hq j).1,(wrap hq j).2]
    simp [show a=1 by omega, Nat.add_comm,Nat.add_left_comm]
  refine ⟨a,b-1,c-1,ha,by omega,by omega,?_⟩
  have hb' : b-1+(j+1)=b+j := by omega
  have hc' : c-1+(j+1)=c+j := by omega
  simp only [Read,hb',hc']

def Anchor (a b c j d : Nat) : Prop := j=d ∨ ¬ Two (a>0) (b>0) (c>0)

theorem representative {p q a b c j d : Nat} (ha : a ≤ 1)
    (hb : b < p) (hc : c < q) (hj : j ≤ d) :
    ∃ x y z k, x ≤ 1 ∧ y < p ∧ z < q ∧ j ≤ k ∧ k ≤ d ∧ Anchor x y z k d ∧
      Read p q a b c j = Read p q x y z k := by
  by_cases s : Anchor a b c j d
  · exact ⟨a,b,c,j,ha,hb,hc,Nat.le_refl _,hj,s,rfl⟩
  have step : j+1 ≤ d := by
    exact Nat.lt_of_le_of_ne hj (fun e => s (Or.inl e))
  have t : Two (a>0) (b>0) (c>0) := Classical.byContradiction (fun n => s (Or.inr n))
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := next_layer (by omega) (by omega) ha hb hc t j
  obtain ⟨u,v,w,k,hu,hv,hw,hk,hl,r,h⟩ := representative hx hy hz step
  exact ⟨u,v,w,k,hu,hv,hw,by omega,hl,r,e.trans h⟩
termination_by d-j

theorem anchor_inj {p q a b c x y z j k d : Nat}
    (ha : a ≤ 1) (hx : x ≤ 1) (hb : b<p) (hc : c<q) (hy : y<p) (hz : z<q)
    (hj : j≤d) (hk : k≤d) (A : Anchor a b c j d) (B : Anchor x y z k d)
    (eq : Read p q a b c j = Read p q x y z k) :
    j=k ∧ a=x ∧ b=y ∧ c=z := by
  unfold Anchor Two at A B
  have h : j=k := by
    by_cases lt : j<k
    · have u := different_layers ha hb hc hy hz lt eq
      unfold Two at u
      omega
    by_cases gt : k<j
    · have u := different_layers hx hy hz hb hc gt eq.symm
      unfold Two at u
      omega
    omega
  subst k
  exact ⟨rfl,same_layer hb hc hy hz eq⟩
end Carry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Carry.quotient
#print axioms Spectrum.History.Counter.Carry.same_layer
#print axioms Spectrum.History.Counter.Carry.different_layers
#print axioms Spectrum.History.Counter.Carry.wrap
#print axioms Spectrum.History.Counter.Carry.next_layer
#print axioms Spectrum.History.Counter.Carry.representative
#print axioms Spectrum.History.Counter.Carry.anchor_inj
