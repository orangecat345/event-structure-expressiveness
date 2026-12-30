import ProbeBasis
namespace Spectrum.History.Counter

open scoped Classical
namespace Basis
set_option maxHeartbeats 700000
variable {n:Nat}

def moments : (n:Nat) → Data n → Data n
| 0,f => f
| n+1,f => fun t=> if t.1 then moments n (lo f) t.2 else moments n (total f) t.2

def avoid : (n : Nat) → Word n → Word n → Bool
| 0,_,_ => true
| n+1,t,x => (!(t.1 && x.1)) && avoid n t.2 x.2

def sumAll : (n:Nat) → Data n → Int
| 0,f => f ()
| n+1,f => sumAll n (lo f) + sumAll n (hi f)

theorem sumPlus (f g : Data n) :
    sumAll n (fun x=>f x+g x)=sumAll n f+sumAll n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumAll,sumAll,sumAll]
    exact (congr (congrArg (fun (x y:Int)=>x+y) (ih (lo f) (lo g))) (ih (hi f) (hi g))).trans
      (by omega)

theorem sumZero (n:Nat) : sumAll n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumAll n (fun _=>0)+sumAll n (fun _=>0)=0
    rw [ih];rfl

theorem momentSum (f:Data n) (t:Word n) :
    moments n f t=sumAll n (fun x=>if avoid n t x then f x else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨b,x⟩
    cases b
    · rw [sumAll]
      change moments n (total f) x = sumAll n (fun y=>if avoid n x y then lo f y else 0) +
         sumAll n (fun y=>if avoid n x y then hi f y else 0)
      rw [ih,←sumPlus]
      congr 1
      funext y
      simp [total];split <;> simp_all
    · rw [sumAll]
      change moments n (lo f) x = sumAll n (fun y=>if avoid n x y then lo f y else 0) +
          sumAll n (fun _=>0)
      rw [sumZero,Int.add_zero,ih]

theorem difference (f g:Data n) :
    moments n (fun x=>f x-g x)=fun t=>moments n f t-moments n g t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : total (fun x=>f x-g x) = fun y=> total f y - total g y := by
      funext x
      simp only [total,lo,hi];omega
    funext t;rw [moments,moments,moments,z]
    dsimp only
    split
    · exact congrFun (ih (lo f) (lo g)) t.2
    · exact congrFun (ih (total f) (total g)) t.2

def supp (F:Family n) (f:Data n) := ∀ x,¬F x → f x=0
def same (F:Family n) (f g:Data n) := ∀ x,basis n F x → moments n f x=moments n g x

theorem totalSupp {F:Family (n+1)} {f:Data (n+1)} (h:supp F f) :
    supp (cup F) (total f) := by
  intro x k
  exact show lo f x + hi f x=0 from
    (congr (congrArg Int.add (h _ (fun t=>k (.inl t)))) (h _ (fun t=>k (.inr t)))).trans rfl

theorem zeroKer {F:Family n} {f:Data n} (a:supp F f)
    (h:∀ x,basis n F x→moments n f x=0) : ∀ y,f y=0 := by
  induction n with
  | zero =>
    intro y
    by_cases t : F y
    · exact h y t
    · exact a y t
  | succ n ih =>
    have t:=ih (totalSupp a) (fun x r=>h (false,x) r)
    have w : supp (cap F) (lo f) := by
      intro x r
      by_cases e:lo F x
      · have s : hi f x=0:=a _ (fun d=>r ⟨e,d⟩)
        have u:=t x;unfold total at u;omega
      exact a _ e
    have l:=ih w (fun x r=>h (true,x) r)
    rintro ⟨b,y⟩
    cases b
    · exact l y
    · exact show hi f y=0 from by
        have s:=t y;unfold total at s
        have v:=l y;omega

theorem injective {F:Family n} {f g:Data n} (a:supp F f) (b:supp F g)
    (e:same F f g) : f=g := by
  have h : supp F (fun x=>f x-g x) := fun x r=>by simp [a x r,b x r]
  have w:=zeroKer h (fun x r=>by rw [difference];simp [e x r])
  funext y
  have z:f y-g y=0:=w y
  omega
end Basis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Basis.sumPlus
#print axioms Spectrum.History.Counter.Basis.sumZero
#print axioms Spectrum.History.Counter.Basis.momentSum
#print axioms Spectrum.History.Counter.Basis.difference
#print axioms Spectrum.History.Counter.Basis.totalSupp
#print axioms Spectrum.History.Counter.Basis.zeroKer
#print axioms Spectrum.History.Counter.Basis.injective
