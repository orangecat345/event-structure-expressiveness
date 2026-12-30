import ControllerProduct

/-!
An explicit, repeatedly reset choice between the concurrent pair a,b and the
alternative z. All legal action permissions are observed. Every code is used.
An exact width of type I means a uniform coding into I at every cut and one
cut containing an injective copy of I. A Word Bool n has n independent bits.
-/
namespace ControllerAudit.Product

variable {C S A O B T E P I J : Type}

def Word (X : Type) : Nat → Type
  | 0 => Unit
  | n+1 => X × Word X n

def Tags (X : Type) : Nat → Type
  | 0 => Empty
  | n+1 => X ⊕ Tags X n

def repeatDevice (D : Device C S A O) :
    (n : Nat) → Device (Word C n) (Word S n) (Tags A n) (Word O n)
  | 0 => ⟨(),(),fun _ _ _ => False,fun _ _ => none,fun _ => (),fun _ => ()⟩
  | n+1 => independent D (repeatDevice D n)

def AllUsed (D : Device C S A O) : Prop := ∀ s, ∃ c, Reach D c s

structure Exact (D : Device C S A O) (I : Type) : Prop where
  upper : ∀ c, ∃ f : S → I, ∀ s t, Reach D c s → Reach D c t → f s = f t → s = t
  lower : ∃ c, ∃ embed : I → S, (∀ i, Reach D c (embed i)) ∧
    ∀ i j, embed i = embed j → i = j

variable {D : Device C S A O} {F : Device B T E P}

theorem exact_product (d : Exact D I) (e : Exact F J) :
    Exact (independent D F) (I × J) where
  upper := by
    rintro ⟨c,b⟩
    obtain ⟨r,hr⟩ := d.upper c
    obtain ⟨u,hu⟩ := e.upper b
    refine ⟨fun p => (r p.1,u p.2),?_⟩
    rintro ⟨s,t⟩ ⟨x,y⟩ h k eq
    have m := projections D F h
    have n := projections D F k
    exact Prod.ext (hr _ _ m.1 n.1 (congrArg Prod.fst eq))
      (hu _ _ m.2 n.2 (congrArg Prod.snd eq))
  lower := by
    obtain ⟨c,f,p,r⟩ := d.lower
    obtain ⟨b,g,q,u⟩ := e.lower
    refine ⟨(c,b),fun z => (f z.1,g z.2),fun z => interleave D F (p z.1) (q z.2),?_⟩
    intro i j h
    exact Prod.ext (r _ _ (congrArg Prod.fst h)) (u _ _ (congrArg Prod.snd h))

theorem exact_repeat (d : Exact D I) (n : Nat) :
    Exact (repeatDevice D n) (Word I n) := by
  induction n with
  | zero =>
    change Exact _ Unit
    constructor
    · intro _
      exact ⟨fun _ => (), fun s t _ _ _ => @Subsingleton.elim Unit _ s t⟩
    · exact ⟨(),fun _ => (),fun _ => .start,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    exact exact_product d ih

theorem used_repeat (h : AllUsed D) (n : Nat) :
    AllUsed (repeatDevice D n) := by
  induction n with
  | zero =>
    intro s
    cases s
    exact ⟨(),.start⟩
  | succ n ih =>
    rw [repeatDevice]
    rintro ⟨s,t⟩
    obtain ⟨c,hc⟩ := h s
    obtain ⟨d,hd⟩ := ih t
    exact ⟨(c,d),interleave _ _ hc hd⟩

theorem correct_repeat (h : Correct D) (n : Nat) :
    Correct (repeatDevice D n) := by
  induction n with
  | zero =>
    intro c s _
    exact ⟨rfl, fun _ _ e => False.elim e⟩
  | succ n ih =>
    rw [repeatDevice]
    exact sound _ (together _ _ (complete _ h) (complete _ ih))

theorem same_max_repeat {H : Device C S A O}
    (eq : ∀ c s, MaxRel D c s ↔ MaxRel H c s) (n : Nat) :
    ∀ c s, MaxRel (repeatDevice D n) c s ↔ MaxRel (repeatDevice H n) c s := by
  induction n with
  | zero => intro c s; rfl
  | succ n ih =>
    rw [repeatDevice,repeatDevice]
    rintro ⟨c,b⟩ ⟨s,t⟩
    exact (max_product D (repeatDevice D n) c b s t).trans
      ((and_congr (eq c s) (ih b t)).trans (max_product H (repeatDevice H n) c b s t).symm)

namespace Diamond

inductive Cut | root | afterA | afterB | joined | solo deriving DecidableEq
inductive Action | a | b | z | reset deriving DecidableEq
inductive Offer | abz | onlyB | onlyA | onlyReset deriving DecidableEq
open Cut Action Offer

def report : Cut → Offer
  | root => abz
  | afterA => onlyB
  | afterB => onlyA
  | joined | solo => onlyReset

def move (remember : Bool) : Cut → Action → Option Cut
  | root, a => some afterA
  | root, b => some afterB
  | root, z => some solo
  | afterA, b => some joined
  | afterB, a => some (if remember then solo else joined)
  | joined, reset | solo, reset => some root
  | _, _ => none

def system (remember : Bool) : Device Cut Cut Action Offer where
  resetCut := root
  resetCode := root
  legal c i d := move false c i = some d
  next := move remember
  expected := report
  output := report

def agrees (c s : Cut) : Prop := report s = report c

theorem whole (m : Bool) : Certificate (system m) agrees where
  start := rfl
  agree _ _ h := h
  step := by
    intro c s h i d hd
    change move false c i = some d at hd
    change ∃ t, move m s i = some t ∧ report t = report d
    change report s = report c at h
    cases c <;> cases s <;> simp [report] at h
    all_goals cases i <;> simp [move] at hd
    all_goals subst d <;> cases m <;> simp [move,report]

theorem max_exact (m : Bool) (c s : Cut) :
    MaxRel (system m) c s ↔ report s = report c := by
  constructor
  · rintro ⟨_,cert,h⟩
    exact cert.agree _ _ h
  · intro h
    exact ⟨agrees,whole m,h⟩

theorem diagonal (m : Bool) (c : Cut) : Reach (system m) c c := by
  have ha : Reach (system m) afterA afterA := .fire (a:=a) .start rfl rfl
  cases c with
  | root => exact .start
  | afterA => exact ha
  | afterB => exact .fire (a:=b) .start rfl rfl
  | joined => exact .fire (a:=b) ha rfl rfl
  | solo => exact .fire (a:=z) .start rfl rfl

theorem narrow : Exact (system false) Unit where
  upper := by
    have diag : Certificate (system false) (fun c s => c = s) := by
      refine ⟨rfl, ?_, ?_⟩
      · rintro c _ rfl
        rfl
      · rintro c _ rfl i d e
        exact ⟨d,e,rfl⟩
    intro c
    exact ⟨fun _ => (),fun s t hs ht _ =>
      (least _ diag c s hs).symm.trans (least _ diag c t ht)⟩
  lower := ⟨root,fun _ => root,fun _ => .start,fun _ _ _ => Subsingleton.elim _ _⟩

theorem wide : Exact (system true) Bool where
  upper := by
    intro c
    refine ⟨fun s => decide (s = solo),?_⟩
    intro s t x y eq
    have h : report s = report t :=
      (least _ (whole true) c s x).trans (least _ (whole true) c t y).symm
    cases s <;> cases t <;> simp_all [report]
  lower := by
    have hb := diagonal true afterB
    have other : Reach (system true) joined solo := .fire (a:=a) hb rfl rfl
    refine ⟨joined,fun b => if b then solo else joined,?_,?_⟩
    · intro i
      cases i
      · exact diagonal true joined
      · exact other
    · intro i j eq
      cases i <;> cases j <;> simp_all

/-- For every number of copies, both systems use every code, agree on the
greatest relation, and have width indexed by singleton words and binary words. -/
theorem separation (n : Nat) :
    let X := repeatDevice (system false) n
    let Y := repeatDevice (system true) n
    Correct X ∧ Correct Y ∧ AllUsed X ∧ AllUsed Y ∧
    (∀ c s, MaxRel X c s ↔ MaxRel Y c s) ∧
    Exact X (Word Unit n) ∧ Exact Y (Word Bool n) := by
  exact ⟨correct_repeat (sound _ (whole false)) n,correct_repeat (sound _ (whole true)) n,
    used_repeat (D:=system false) (fun s => ⟨s, diagonal false s⟩) n,
    used_repeat (D:=system true) (fun s => ⟨s, diagonal true s⟩) n,
    same_max_repeat (D:=system false) (H:=system true)
      (fun c s => (max_exact false c s).trans (max_exact true c s).symm) n,
    exact_repeat narrow n,exact_repeat wide n⟩

#print axioms exact_product
#print axioms exact_repeat
#print axioms used_repeat
#print axioms correct_repeat
#print axioms same_max_repeat
#print axioms whole
#print axioms max_exact
#print axioms diagonal
#print axioms narrow
#print axioms wide
#print axioms separation
end Diamond
end ControllerAudit.Product
