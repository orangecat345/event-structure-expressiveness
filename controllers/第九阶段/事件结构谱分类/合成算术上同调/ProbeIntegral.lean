import ProbeInject
namespace Spectrum.History.Counter

open scoped Classical
namespace Basis
set_option maxHeartbeats 700000
variable {n : Nat}

def put (x y : Data n) : Data (n+1) := fun t=>if t.1 then y t.2 else x t.2
theorem putTotal (a t:Data n) : total (put a (fun x=>t x-a x))=t := by
  funext x
  simp [total,lo,hi,put];omega

theorem plusMom (f g:Data n) (x:Word n) :
    moments n (fun j=>f j+g j) x=moments n f x + moments n g x := by
  have u : (fun j=> (f j+g j)-f j)=g := by funext i;omega
  have e:=congrFun (difference (fun j=>f j+g j) f) x
  rw [u] at e
  omega

def fits (F:Family n) (f y:Data n) :=
  supp F f ∧ ∀ t,basis n F t → moments n f t=y t

/-- Interpolate arbitrary *integral* answers. No rational division. -/
theorem onto (F:Family n) (y:Data n) : ∃ f, fits F f y := by
  induction n with
  | zero =>
    refine ⟨fun x=>if F x then y x else 0,?_,?_⟩
    · intro x r;simp [r]
    · intro x r;exact ite_eq_left (show F x from r)
  | succ n ih =>
    obtain ⟨t,a,b⟩:=ih (cup F) (lo y)
    let u : Data n := fun i=>if hi F i then 0 else t i
    obtain ⟨v,c,d⟩:=ih (cap F) (fun i=> hi y i-moments n u i)
    let l : Data n := fun x=>u x+v x
    let r : Data n := fun x=>t x-l x
    refine ⟨put l r,?_,?_⟩
    · rintro ⟨j,x⟩ k
      cases j
      · have e : ¬lo F x := k
        have z:=c x (fun w=>e w.1)
        by_cases w:hi F x
        · change u x+v x=0
          simp [u,w,z]
        have zero:=a x (fun f=>f.elim e w)
        change u x+v x=0
        simp [u,zero,z]
      · have e : ¬hi F x := k
        have z:=c x (fun w=>e w.2)
        change t x-(u x+v x)=0
        simp [u,e,z]
    · rintro ⟨j,x⟩ k
      cases j
      · change moments n (total (put l r)) x=lo y x
        unfold r;rw [putTotal];exact b x k
      · have w : moments n v x=hi y x-moments n u x:=d x k
        change moments n (fun i=> u i + v i) x=hi y x
        rw [plusMom];omega

theorem integral (F:Family n) (y:Data n) :
    ∃ f, fits F f y ∧ ∀ g,fits F g y→g=f := by
  obtain ⟨f,c⟩:=onto F y
  exact ⟨f,c,fun _ w=>injective w.1 c.1 (fun x e=>(w.2 x e).trans (c.2 x e).symm)⟩

/-- Removing even one coordinate from this basis leaves a signed ambiguity. -/
theorem essential {F:Family n} {t:Word n} (b:basis n F t) :
    ∃ f,supp F f ∧ moments n f t=1 ∧ ∀ u,basis n F u→u≠t→moments n f u=0 := by
  obtain ⟨f,w,v⟩:=onto F (fun u=>if u=t then 1 else 0)
  exact ⟨f,w,by simpa using v t b,fun u y m=>by simpa [m] using v u y⟩
end Basis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Basis.putTotal
#print axioms Spectrum.History.Counter.Basis.plusMom
#print axioms Spectrum.History.Counter.Basis.onto
#print axioms Spectrum.History.Counter.Basis.integral
#print axioms Spectrum.History.Counter.Basis.essential
