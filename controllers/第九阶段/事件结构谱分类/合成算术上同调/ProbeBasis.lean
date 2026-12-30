import Std
namespace Spectrum.History.Counter

open scoped Classical
namespace Basis
set_option maxHeartbeats 500000

def Word : Nat → Type
| 0 => Unit
| n+1 => Bool × Word n

abbrev Family (n:Nat) := Word n → Prop
abbrev Data (n:Nat) := Word n → Int

variable {n : Nat}
def lo {α:Type} (F : Word (n+1) → α) (x:Word n) := F (false,x)
def hi {α:Type} (F : Word (n+1) → α) (x:Word n) := F (true,x)
def cup (F:Family (n+1)) (x:Word n) := lo F x ∨ hi F x
def cap (F:Family (n+1)) (x:Word n) := lo F x ∧ hi F x
def total (f:Data (n+1)) (x:Word n) := lo f x + hi f x

noncomputable def size : (n:Nat) → Family n → Nat
| 0,F => if F () then 1 else 0
| n+1,F => size n (lo F) + size n (hi F)

def wt : (n:Nat) → Word n → Nat
| 0,_ => 0
| n+1,x => wt n x.2 + if x.1 then 1 else 0

def inside : (n:Nat) → Word n → Word n → Bool → Prop
| 0,_,_,_ => True
| n+1,x,y,b => (x.1=true → y.1=b) ∧ inside n x.2 y.2 b

def sub (F G:Family n) := ∀ ⦃x⦄,F x → G x

def basis : (n:Nat) → Family n → Family n
| 0,F => F
| n+1,F => fun t => if t.1 then basis n (cap F) t.2 else basis n (cup F) t.2

theorem size_mono {F G:Family n} (h:sub F G) : size n F ≤ size n G := by
  induction n with
  | zero =>
    have u := @h ()
    simp only [size];split <;> split <;> grind
  | succ n ih =>
    rw [size,size]
    exact Nat.add_le_add (ih (fun _ v=>h v)) (ih (fun _ v=>h v))

theorem size_add (F G:Family n) :
    size n (fun x=>F x ∨ G x) + size n (fun x=>F x ∧ G x) = size n F + size n G := by
  induction n with
  | zero => simp only [size];split <;> split <;> split <;> split <;> grind
  | succ n ih =>
    have a:=ih (lo F) (lo G)
    have b:=ih (hi F) (hi G)
    rw [size,size,size,size,Nat.add_add_add_comm]
    exact (congr (congrArg Nat.add a) b).trans (Nat.add_add_add_comm _ _ _ _)

theorem split_size (F:Family (n+1)) :
    size n (cup F) + size n (cap F) = size (n+1) F :=
  size_add (lo F) (hi F)

theorem basis_size (F:Family n) : size n (basis n F)=size n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change size n (basis n (cup F)) + size n (basis n (cap F))=_
    rw [ih,ih,split_size]

theorem small {F:Family n} {t:Word n} (a:basis n F t) :
    2^wt n t ≤ size n F := by
  induction n with
  | zero => change F () at a; simp [size,wt,a]
  | succ n ih =>
    have h:=split_size F
    rcases t with ⟨b,x⟩
    cases b
    · have s:=ih (F:=cup F) (t:=x) a
      simp only [wt,Bool.false_eq_true,↓reduceIte,Nat.add_zero];omega
    · have s:=ih (F:=cap F) (t:=x) a
      have r:=size_mono (F:=cap F) (G:=cup F) (fun _ u=>.inl u.1)
      simp only [wt,↓reduceIte,Nat.pow_succ];omega

theorem both {F:Family n} {t:Word n} (a:basis n F t) (b:Bool) :
    ∃ y,F y ∧ inside n t y b := by
  induction n with
  | zero => exact ⟨(),a,trivial⟩
  | succ n ih =>
    rcases t with ⟨e,x⟩
    cases e
    · obtain ⟨y,c,d⟩:=ih (F:=cup F) (t:=x) a
      rcases c with c|c
      · exact ⟨(false,y),c,by simp [inside,d]⟩
      · exact ⟨(true,y),c,by simp [inside,d]⟩
    · obtain ⟨y,⟨c,e⟩,d⟩:=ih (F:=cap F) (t:=x) a
      cases b
      · exact ⟨(false,y),c,by simp [inside,d]⟩
      · exact ⟨(true,y),e,by simp [inside,d]⟩

theorem length_bound {x y:Word n} {b:Bool} (h:inside n x y b) :
    (b=true → wt n x ≤ wt n y) ∧ (b=false → wt n x + wt n y ≤ n) := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [inside] at h
    have z:=ih h.2
    rw [wt,wt];split <;> split <;> grind

theorem budget {F:Family n} {t:Word n} (a:basis n F t) (u v:Nat)
    (h:∀ x,F x → wt n x<u ∧ n+1≤wt n x+v) :
    wt n t+1≤u ∧ wt n t+1≤v ∧ 2^wt n t≤size n F := by
  obtain ⟨x,r,w⟩:=both a true
  obtain ⟨y,s,z⟩:=both a false
  have f:=(length_bound w).1 rfl
  have g:=(length_bound z).2 rfl
  have c:=h x r
  have d:=h y s
  exact ⟨by omega,by omega,small a⟩

end Basis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Basis.size_mono
#print axioms Spectrum.History.Counter.Basis.size_add
#print axioms Spectrum.History.Counter.Basis.split_size
#print axioms Spectrum.History.Counter.Basis.basis_size
#print axioms Spectrum.History.Counter.Basis.small
#print axioms Spectrum.History.Counter.Basis.both
#print axioms Spectrum.History.Counter.Basis.length_bound
#print axioms Spectrum.History.Counter.Basis.budget
