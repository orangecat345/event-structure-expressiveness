import Std
namespace Spectrum.History.Counter
namespace Inquiry
set_option maxHeartbeats 650000

/-- Number of unordered pairs, keeping the recurrence explicit. -/
def tri : Nat → Nat
| 0 => 0
| n+1 => tri n+n

theorem pairs (n:Nat) : 2*tri n+n=n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- The non-counting hypotheses of the activation argument. -/
theorem pay {k a b c s t : Nat}
    (hs:a≤s) (ht:k*b≤t) (hc:k*a≤c+a+tri k) :
    k*(a+b)≤s+t+c+tri k := by
  rw [Nat.mul_add]
  omega

theorem subtractRow (m n : Nat) :
    (n+1)*(m+1)+tri m=n*m+tri (m+1)+(n+1) := by
  rw [tri,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem jump {a b : Nat} (ha:2≤a) (hb:3≤b) :
    7*a+4*b ≤ 4*(a*b)+7 := by
  have d:(a-2)*(b-3)+2*b+3*a=a*b+6 := by
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le ha
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hb
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_comm]
    <;> omega
  omega

theorem charge {a b h : Nat} (ha:2≤a) (hb:3≤b) (recBound:h≤3*(b*b)) :
    4*(a+b)+2*(a*b)+3*(a*(a+1))+h ≤ 3*((a+b)*(a+b))+7 := by
  have q:=jump ha hb
  rw [Nat.mul_add a a 1,Nat.mul_one,Nat.add_mul, Nat.mul_add a a b, Nat.mul_add b a b,
      Nat.mul_comm b a]
  omega

inductive Audit : Nat → Nat → Prop
  | stop (r i:Nat) (bound : i≤3*r) : Audit r i
  | next {a b i h:Nat} (ha:2≤a) (hb:3≤b) (sub:Audit b h)
    (step:i+7≤4*(a+b)+2*(a*b)+3*(a*(a+1))+h) : Audit (a+b) i

theorem quadratic {r i:Nat} (a:Audit r i) : i≤3*(r*r) := by
  induction a with
  | stop n t e =>
    cases n with
    | zero => exact e
    | succ n =>
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | next ha hb _ step ih => exact Nat.le_of_add_le_add_right (Nat.le_trans step (charge ha hb ih))

theorem sparse {n m i c:Nat} (p:Audit m i) (h:n≥3*(m*m)+tri m)
    (q:c+n≤n*m+i) : c+tri m≤n*m := by
  have e:=quadratic p
  omega

theorem preserved {n m:Nat} (p:n+1≥3*((m+1)*(m+1))+tri (m+1)) :
    n≥3*(m*m)+tri m := by
  rw [tri,Nat.add_mul,Nat.mul_add m m 1,Nat.mul_one,Nat.one_mul] at p
  omega
end Inquiry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Inquiry.pairs
#print axioms Spectrum.History.Counter.Inquiry.pay
#print axioms Spectrum.History.Counter.Inquiry.subtractRow
#print axioms Spectrum.History.Counter.Inquiry.jump
#print axioms Spectrum.History.Counter.Inquiry.charge
#print axioms Spectrum.History.Counter.Inquiry.quadratic
#print axioms Spectrum.History.Counter.Inquiry.sparse
#print axioms Spectrum.History.Counter.Inquiry.preserved
