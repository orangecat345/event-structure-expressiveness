import Std
namespace Spectrum.History.Counter
namespace Inquiry
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Fin 6 enumerates a pair, its complement, then the other two pairs of axes.
The earlier representative in each axis has even index. -/
def hit (p q : Fin 6) : Nat :=
  if p=q then 2 else if p.val/2=q.val/2 then 0 else 1

def score (r : Bool) (x p : Fin 6) : Nat := r.toNat + hit x p
def complete (r : Bool) (x : Fin 6) : Nat × Nat × Nat :=
  let s := score r x 0
  let t := score r x 2
  (s,t,if s=t then score r x 4 else r.toNat)

theorem equalFirst :
    ∀ r : Bool, ∀ x : Fin 6, score r x 0=score r x 2 ↔ 4≤x.val := by
  decide

theorem three :
    ∀ r s : Bool, ∀ x y : Fin 6,
      complete r x=complete s y → r=s ∧ x=y := by
  decide

/-- With a contrast of at least two, only two extremes can tie. -/
theorem strong {d i j:Nat} (a:2≤d) (b:i≤2) (h:d+j=i) :
    d=2 ∧ i=2 ∧ j=0 := by omega

/-- Two choices on one side and a single marked label on the other. -/
def single (r : Bool) (x : Fin 3) :=
  (r.toNat+(if x=0 then 1 else 0),r.toNat+(if x=1 then 1 else 0))
theorem weakSingle :
    ∀ r s : Bool, ∀ x y : Fin 3,
      single r x=single s y → r=s ∧ x=y := by decide

theorem weakOff {d:Int} (h : ¬(d≥1 ∨ d≤ -2)) : d*(d+1)=0 := by
  have : d=0 ∨ d= -1 := by omega
  rcases this with rfl | rfl <;> decide

theorem witnessOn {d:Int} (h : 0<d) : d*(d+1)≠0 := by
  have t := Int.mul_pos h (show 0<d+1 by omega)
  omega

/-- A subset of size t can only differ from another t-set by losing an entry.
The argument here represents subsets by lists of bits. -/
def dist (u v : List Bool) : Nat :=
  match u,v with
  | x::xs,y::ys => (if x=y then 0 else 1) + dist xs ys
  | _,_ => 0
def ones : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat+ones xs
def meetCount (u v : List Bool) : Nat :=
  match u,v with
  | x::xs,y::ys => (x && y).toNat+meetCount xs ys
  | _,_ => 0

theorem distance {u v:List Bool} (h:u.length=v.length) :
    dist u v+2*meetCount u v=ones u+ones v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [dist,ones,meetCount]
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      have e:=ih (v:=ys) (by simpa using h)
      cases x <;> cases y <;> simp [dist,ones,meetCount] <;> omega

theorem zeroDist {u v:List Bool} (h:u.length=v.length) (z:dist u v=0) :
    u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      by_cases c:x=y
      · subst y
        simp [dist] at z
        rw [ih (v:=ys) (by simpa using h) z]
      · simp [dist,c] at z

theorem markGap {u v:List Bool} (h:u.length=v.length)
    (c:ones u=ones v) (ne:u≠v) : meetCount u v < ones u := by
  have d:=distance h
  have e:dist u v≠0:=fun t=>ne (zeroDist h t)
  omega
end Inquiry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Inquiry.equalFirst
#print axioms Spectrum.History.Counter.Inquiry.three
#print axioms Spectrum.History.Counter.Inquiry.strong
#print axioms Spectrum.History.Counter.Inquiry.weakSingle
#print axioms Spectrum.History.Counter.Inquiry.weakOff
#print axioms Spectrum.History.Counter.Inquiry.witnessOn
#print axioms Spectrum.History.Counter.Inquiry.distance
#print axioms Spectrum.History.Counter.Inquiry.zeroDist
#print axioms Spectrum.History.Counter.Inquiry.markGap
