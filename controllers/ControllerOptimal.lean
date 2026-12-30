import ControllerPacking

/-!
Nine cuts from a,b competing with u,v,t. Distinct sides conflict. On the
second side u and v conflict and t is concurrent with either. There are three
separate return labels. Only a,b,u,v,x,y permissions are reported, encoded
as a mask. The environment supplies legal actions, including t and r.
-/
namespace ControllerAudit.Product.Optimal

inductive Code | start | ca | cb | cu | cv | ct | cut | cvt deriving DecidableEq
inductive Cut | base (code : Code) | both deriving DecidableEq
inductive Event | a | b | u | v | t | r | x | y deriving DecidableEq

open Code Cut Event

def physical : Cut → Event → Option Cut
  | base start, a => some (base ca)
  | base start, b => some (base cb)
  | base start, u => some (base cu)
  | base start, v => some (base cv)
  | base start, t => some (base ct)
  | base ca, b | base cb, a => some both
  | base cu, t | base ct, u => some (base cut)
  | base cv, t | base ct, v => some (base cvt)
  | both, r | base cut, x | base cvt, y => some (base start)
  | _, _ => none

def permissions (c : Cut) : Nat :=
  (if (physical c a).isSome then 1 else 0) + (if (physical c b).isSome then 2 else 0) +
  (if (physical c u).isSome then 4 else 0) + (if (physical c v).isSome then 8 else 0) +
  (if (physical c x).isSome then 16 else 0) + (if (physical c y).isSome then 32 else 0)

def update (split : Bool) : Code → Event → Option Code
  | start, a => some ca
  | start, b => some cb
  | start, u => some cu
  | start, v => some cv
  | start, t => some ct
  | ca, b => some cu
  | cb, a => some (if split then cv else cu)
  | cu, t | ct, u => some cut
  | cv, t | ct, v => some cvt
  | cu, r | cv, r | cut, x | cvt, y => some start
  | _, _ => none

def machine (split : Bool) : Device Cut Code Event Nat where
  resetCut := base start
  resetCode := start
  legal c i d := physical c i = some d
  next := update split
  expected := permissions
  output s := permissions (base s)

def allowed (extra : Bool) : Cut → Code → Prop
  | base i, s => s=i
  | both, s => s=cu ∨ (extra=true ∧ s=cv)

theorem invariant (m k : Bool) (admitSplit : m=true → k=true) :
    Certificate (machine m) (allowed k) where
  start := rfl
  agree := by
    intro c s h
    cases c with
    | base i =>
      change s=i at h
      subst s
      rfl
    | both =>
      rcases h with eq | ⟨_,eq⟩ <;> subst s <;> rfl
  step := by
    intro c s h i d e
    change physical c i = some d at e
    change ∃ j, update m s i = some j ∧ allowed k d j
    cases c with
    | both =>
      cases i <;> simp [physical] at e
      subst d
      rcases h with eq | ⟨_,eq⟩ <;> subst s <;> exact ⟨start,rfl,rfl⟩
    | base j =>
      change s=j at h
      subst s
      cases j <;> cases i <;> simp [physical] at e
      all_goals subst d
      all_goals cases m <;> simp_all [update,allowed]

theorem used (m : Bool) (s : Code) : Reach (machine m) (base s) s := by
  have p : Reach (machine m) (base ct) ct := .fire (a:=t) .start rfl rfl
  cases s with
  | start => exact .start
  | ca => exact .fire (a:=a) .start rfl rfl
  | cb => exact .fire (a:=b) .start rfl rfl
  | cu => exact .fire (a:=u) .start rfl rfl
  | cv => exact .fire (a:=v) .start rfl rfl
  | ct => exact p
  | cut => exact .fire (a:=u) p rfl rfl
  | cvt => exact .fire (a:=v) p rfl rfl

theorem unique_test (m : Bool) (i j : Code) (ne : i ≠ j) :
    Test (machine m) (base i) (base j) := by
  simp only [Test,machine]
  cases i <;> cases j <;> first
    | exact False.elim (ne rfl)
    | exact Or.inl (by decide)
    | exact Or.inr ⟨t,base cut,base cvt,rfl,rfl,by decide⟩
    | exact Or.inr ⟨t,base cvt,base cut,rfl,rfl,by decide⟩

theorem pack (m : Bool) : Packing (machine m) Code :=
  ⟨base,fun i => ⟨i,used m i⟩,unique_test m⟩

theorem greatest (m : Bool) (c : Cut) (s : Code) :
    MaxRel (machine m) c s ↔ allowed true c s := by
  constructor
  · rintro ⟨R,cert,h⟩
    have fixed := least _ cert
    have out : permissions (base s) = permissions c := cert.agree c s h
    cases c with
    | both =>
      cases s <;> simp_all [allowed,permissions,physical]
    | base i =>
      change s = i
      apply Classical.byContradiction
      intro neq
      rcases unique_test m s i neq with diff | ⟨evt,p,q,e,f,diff⟩
      · exact diff out
      · obtain ⟨j,eq,x⟩ := cert.step _ _ (fixed _ _ (used m s)) evt p e
        obtain ⟨k,other,y⟩ := cert.step _ _ h evt q f
        cases Option.some.inj (eq.symm.trans other)
        exact diff ((cert.agree _ _ x).symm.trans (cert.agree _ _ y))
  · intro h
    exact ⟨_,invariant m true (fun _ => rfl),h⟩

theorem width_one : Exact (machine false) Unit where
  upper := by
    intro c
    refine ⟨fun _ => (),?_⟩
    intro s t h k _
    have p := least _ (invariant false false id) _ _ h
    have q := least _ (invariant false false id) _ _ k
    cases c <;> simp [allowed] at p q <;> exact p.trans q.symm
  lower := ⟨_,fun _ => start,fun _ => .start,fun _ _ _ => Subsingleton.elim _ _⟩

theorem width_two : Exact (machine true) Bool where
  upper := by
    intro c
    refine ⟨fun s => decide (s=cv),?_⟩
    intro s t h k same
    have p := least _ (invariant true true id) _ _ h
    have q := least _ (invariant true true id) _ _ k
    cases c with
    | base j => exact (show s=j from p).trans (show t=j from q).symm
    | both =>
      rcases p with rfl | ⟨_,rfl⟩ <;> rcases q with rfl | ⟨_,rfl⟩ <;> simp_all
  lower := by
    refine ⟨both,fun i => if i then cv else cu,?_,?_⟩
    · intro i
      cases i
      · exact .fire (a:=b) (used true ca) rfl rfl
      · exact .fire (a:=a) (used true cb) rfl rfl
    · intro i j eq
      cases i <;> cases j <;> simp_all

/-- Both implementations reach 8^n codes. No correct controller on the same
plant can use fewer, even with arbitrary joint storage and update. -/
theorem minimum {T : Type} (n : Nat)
    (H : Device (Word Cut n) T (Tags Event n) (Word Nat n))
    (plant : SamePlant (repeatDevice (machine false) n) H) (ok : Correct H) :
    ∃ f : Word Code n → T, (∀ i, ∃ c, Reach H c (f i)) ∧ ∀ i j, f i = f j → i = j :=
  packing_lower (packing_repeat (pack false) n) plant ok

theorem common_contract (n : Nat) :
    SamePlant (repeatDevice (machine false) n) (repeatDevice (machine true) n) :=
  same_plant_repeat (D:=machine false) (H:=machine true)
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ => rfl⟩ n

theorem optimal_separation (n : Nat) :
    let X := repeatDevice (machine false) n
    let Y := repeatDevice (machine true) n
    Correct X ∧ Correct Y ∧ AllUsed X ∧ AllUsed Y ∧
    (∀ c s, MaxRel X c s ↔ MaxRel Y c s) ∧
    Exact X (Word Unit n) ∧ Exact Y (Word Bool n) := by
  exact ⟨correct_repeat (sound _ (invariant false false id)) n,
    correct_repeat (sound _ (invariant true true id)) n,
    used_repeat (D:=machine false) (fun s => ⟨_,used false s⟩) n,
    used_repeat (D:=machine true) (fun s => ⟨_,used true s⟩) n,
    same_max_repeat (D:=machine false) (H:=machine true)
      (fun c s => (greatest false c s).trans (greatest true c s).symm) n,
    exact_repeat width_one n,exact_repeat width_two n⟩

#print axioms invariant
#print axioms used
#print axioms unique_test
#print axioms pack
#print axioms greatest
#print axioms width_one
#print axioms width_two
#print axioms minimum
#print axioms common_contract
#print axioms optimal_separation
end ControllerAudit.Product.Optimal
