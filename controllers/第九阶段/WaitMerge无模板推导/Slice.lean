import Restrict
import Semantics
namespace WM.Slice
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J : Type} [DecidableEq J] (e : J → Bool)

def contract : Act J → Act J → Int
  | .input i, .input k => if i=k then 0 else 1
  | .post, .input _ => 1
  | .back, .input k => if e k then 2 else 1
  | .back, .post => 1
  | _,_ => 0

theorem transit (u v w : Act J) :
    contract e u w ≤ contract e u v + contract e v w := by
  cases u <;> cases v <;> cases w <;> simp [contract] <;>
    repeat' first | omega | split
  all_goals grind

variable (l : List J) (al : ∀ i, i ∈ l)
def net (l : List J) (al : ∀ i, i ∈ l) : Net (Act J) where
  names := .post :: .back :: (l.map Act.input)
  all := by intro i; cases i <;> simp [al]
  d := contract e
  zero := by intro i; cases i <;> simp [contract]
  pos := by intro a b; cases a <;> cases b <;> simp [contract] <;> split <;> omega
  tri := transit e
  live := by
    intro i k h
    cases i <;> cases k <;> simp_all [contract]
    all_goals split <;> omega

def unpack (x : Counts (Act J)) : WM.State J :=
  ⟨fun i => decide (x (.input i)=x .post+1), decide (x .post=x .back+1)⟩

abbrev potential (x : Counts (Act J)) := ∀ a b, x b-x a ≤ contract e a b
abbrev enabled (x : Counts (Act J)) (j : Act J) :=
  ∀ i, i ≠ j → x j - x i < contract e i j

theorem valid {x : Counts (Act J)} (v : potential e x) : WM.Valid e (unpack x) := by
  intro i
  have r:=v .back (.input i)
  simp [unpack,contract] at *
  split at r <;> grind

theorem permission {x : Counts (Act J)} (v : potential e x) (j : Act J) :
    enabled e x j ↔ WM.Enabled e (unpack x) j := by
  have bf:=v .back .post
  have fb:=v .post .back
  simp [contract] at bf fb
  have lo (i : J) : x .post ≤ x (.input i) := by
    have :=v (.input i) .post
    simp [contract] at this
    omega
  have hi (i : J) : x (.input i) ≤ x .post+1 := by
    have :=v .post (.input i)
    simp [contract] at this
    omega
  cases j with
  | post =>
    simp only [WM.Enabled,unpack,decide_eq_true_eq,decide_eq_false_iff_not]
    constructor
    · intro r
      refine ⟨fun i => ?_,?_⟩
      · have p:=r (.input i) (by simp)
        have :=hi i
        simp [contract] at p
        omega
      · have :=r .back (by simp)
        simp [contract] at this
        omega
    · rintro ⟨h,g⟩ a ne
      cases a with
      | input i => simp [contract,h i]; omega
      | post => contradiction
      | back => simp [contract]; omega
  | back =>
    simp only [WM.Enabled,unpack,decide_eq_true_eq]
    constructor
    · intro r
      have :=r .post (by simp)
      simp [contract] at this
      omega
    · intro p a ne
      cases a with
      | input i => have :=lo i; simp [contract]; omega
      | back => contradiction
      | post => simp [contract]; omega
  | input i =>
    have t:=lo i
    have z:=hi i
    simp only [WM.Enabled,unpack,decide_eq_false_iff_not]
    constructor
    · intro r
      have a:=r .post (by simp)
      have b:=r .back (by simp)
      simp [contract] at a b
      split at b <;> grind
    · rintro ⟨a,b⟩ k ne
      cases k with
      | input u =>
        have :=lo u
        have neq : u≠i := by simpa using ne
        simp [contract,neq]
        omega
      | post => simp [contract]; omega
      | back =>
        simp [contract]
        split <;> grind

theorem advance {x : Counts (Act J)} (v : potential e x) {a : Act J}
    (r : enabled e x a) : unpack (step x a)=WM.next (unpack x) a := by
  have h:=(permission e v a).mp r
  cases a with
  | input i =>
    have lo:=v (.input i) .post
    have hi:=v .post (.input i)
    simp [contract] at lo hi
    simp [unpack,WM.Enabled] at h
    have t : x (.input i)=x .post := by omega
    simp [unpack,WM.next,step]
    funext k
    by_cases g : k=i <;> simp [g,t,WM.put]
  | post =>
    have l:=v .post .back
    have u:=v .back .post
    simp [contract] at l u
    simp [WM.Enabled,unpack] at h
    have t : x .post=x .back := by omega
    simp [unpack,WM.next,step,wait0,h.1,t,show x .back ≠ x .back+1 by omega]
  | back =>
    simp [WM.Enabled,unpack] at h
    simp [unpack,WM.next,step,free,h]
    omega

end WM.Slice
#print axioms WM.Slice.transit
#print axioms WM.Slice.valid
#print axioms WM.Slice.permission
#print axioms WM.Slice.advance

