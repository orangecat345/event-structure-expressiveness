import ProbeIntegral
namespace Spectrum.History.Counter

open scoped Classical
namespace Basis
set_option maxHeartbeats 700000
variable {n:Nat}

def allIn : (n:Nat) → Word n → Word n → Bool
| 0,_,_ => true
| n+1,t,x => (!t.1 || x.1) && allIn n t.2 x.2

def flip : (n:Nat) → Word n → Word n
| 0,_ => ()
| n+1,t => (!t.1,flip n t.2)

def tag (n:Nat) (f:Data n) (t:Word n) :=
  sumAll n (fun x=>if allIn n t x then f x else 0)

def layer (n:Nat) (f:Data n) (j:Nat) : Data n :=
  fun x=>if wt n x=j then f x else 0

def agree (k:Nat) (f g:Data n) :=
  ∀ t,wt n t≤k → tag n f t=tag n g t

def measures (k:Nat) (f g:Data n) :=
  ∀ j,agree k (layer n f j) (layer n g j)

theorem flipped (t:Word n) : wt n (flip n t)+wt n t=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨b,t⟩
    have z:=ih t
    cases b <;> simp [wt,flip] <;> omega

theorem choose (t x:Word n) (e:allIn n t x=true) :
    wt n t≤wt n x ∧ (wt n t=wt n x → t=x) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _=>rfl⟩
  | succ n ih =>
    rcases t with ⟨a,t⟩;rcases x with ⟨b,x⟩
    simp only [allIn,Bool.and_eq_true] at e
    have u:=ih t x e.2
    cases a <;> cases b <;> simp [wt] at * <;> grind

theorem rest (t x:Word n) : avoid n (flip n t) x=allIn n x t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a,t⟩;rcases x with ⟨b,x⟩
    cases a <;> cases b <;> simp [allIn,flip,avoid,ih]

theorem selfTag (t:Word n) : allIn n t t=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a,t⟩
    cases a <;> simp [allIn,ih]

theorem point (t:Word n) (f:Data n) (h:∀ x,t≠x→f x=0) : sumAll n f=f t := by
  induction n with
  | zero => cases t;rfl
  | succ n ih =>
    rcases t with ⟨a,t⟩
    rw [sumAll]
    cases a
    · have s : hi f=(fun _=>0) := funext fun y=>h (true,y) (fun m=>by cases m)
      rw [s,sumZero,Int.add_zero]
      exact ih t (lo f) (fun y z=>h (false,y) (fun m=>by cases m;exact z rfl))
    · have s : lo f=(fun _=>0) := funext fun y=>h (false,y) (fun m=>by cases m)
      rw [s,sumZero,Int.zero_add]
      exact ih t (hi f) (fun y z=>h (true,y) (fun m=>by cases m;exact z rfl))

theorem oneEntry (t:Word n) (v:Int) :
    sumAll n (fun x=>if t=x then v else 0)=v := by
  rw [point t _ (fun x z=>ite_eq_right z)]
  exact ite_eq_left rfl

theorem diagonal (f:Data n) (t:Word n) : tag n (layer n f (wt n t)) t=f t := by
  unfold tag
  refine Eq.trans ?_ (oneEntry t (f t))
  congr 1;funext x
  by_cases h:t=x
  · subst x;simp [selfTag,layer]
  · rw [ite_eq_right h]
    unfold layer
    split <;> rename_i a
    · have z:=choose t x a
      split <;> grind
    · rfl

theorem top (f:Data n) (t:Word n) :
    moments n (layer n f (wt n t)) (flip n t)=f t := by
  rw [momentSum]
  refine Eq.trans ?_ (oneEntry t (f t))
  congr 1;funext x
  rw [rest]
  by_cases h:t=x
  · subst x;simp [selfTag,layer]
  · rw [ite_eq_right h]
    unfold layer
    split <;> rename_i a
    · have z:=choose x t a
      split <;> grind
    · rfl

theorem lowerTag (f:Data (n+1)) (t:Word n) :
    tag (n+1) f (false,t)=tag n (lo f) t+tag n (hi f) t := by
  rfl

theorem upperTag (f:Data (n+1)) (t:Word n) :
    tag (n+1) f (true,t)=tag n (hi f) t := by
  unfold tag;rw [sumAll];unfold lo hi
  simp [allIn,sumZero]

theorem totalTag (f:Data (n+1)) (t:Word n) :
    tag n (total f) t=tag (n+1) f (false,t) := by
  rw [lowerTag]
  unfold tag;rw [←sumPlus]
  congr 1;funext x;unfold total;split <;> simp

theorem complements {k:Nat} {f g:Data n} (h:agree k f g) (t:Word n) (u:wt n t≤k) :
    moments n f t=moments n g t := by
  induction n generalizing k with
  | zero => exact h () u
  | succ n ih =>
    have z:agree k (total f) (total g) := by
      intro x r;rw [totalTag,totalTag];exact h (false,x) (by simpa [wt] using r)
    rcases t with ⟨a,t⟩
    cases a
    · exact ih z t u
    · simp only [wt,↓reduceIte] at u
      have w:agree (k-1) (lo f) (lo g) := by
        intro x r
        have e:=h (false,x) (by simp [wt];omega)
        have d:=h (true,x) (by simp [wt];omega)
        rw [lowerTag,lowerTag] at e
        rw [upperTag,upperTag] at d
        omega
      exact ih w t (by omega)

theorem profileInject {k:Nat} {f g:Data n} (h:measures k f g) (b:n≤2*k+1) :
    f=g := by
  funext t
  by_cases w:wt n t≤k
  · exact (diagonal f t).symm.trans (((h _) t w).trans (diagonal g t))
  have d:=flipped t
  refine (top f t).symm.trans (Eq.trans ?_ (top g t))
  exact complements (h _) _ (by omega)
end Basis
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Basis.flipped
#print axioms Spectrum.History.Counter.Basis.choose
#print axioms Spectrum.History.Counter.Basis.rest
#print axioms Spectrum.History.Counter.Basis.selfTag
#print axioms Spectrum.History.Counter.Basis.oneEntry
#print axioms Spectrum.History.Counter.Basis.diagonal
#print axioms Spectrum.History.Counter.Basis.top
#print axioms Spectrum.History.Counter.Basis.lowerTag
#print axioms Spectrum.History.Counter.Basis.upperTag
#print axioms Spectrum.History.Counter.Basis.totalTag
#print axioms Spectrum.History.Counter.Basis.complements
#print axioms Spectrum.History.Counter.Basis.profileInject
