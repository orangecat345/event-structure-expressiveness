import ControllerOptimal
import ControllerResidual

/-!
On the nine-cut example, requiring exactly one additional permission (t or r)
has an exact cost. The remaining action mask is a function of the report.
-/
namespace ControllerAudit.Product.Optimal
open Cut Code Event

def more (showTest : Bool) (c : Cut) : Nat × Bool :=
  (permissions c, (physical c (if showTest then t else r)).isSome)

def direct (showTest : Bool) : Device Cut Cut Event (Nat × Bool) where
  resetCut := base start
  resetCode := base start
  legal c e d := physical c e = some d
  next := physical
  expected := more showTest
  output := more showTest

def readMask (showTest : Bool) (obs : Nat × Bool) (evt : Event) : Bool :=
  match evt with
  | a => obs.1.testBit 0
  | b => obs.1.testBit 1
  | u => obs.1.testBit 2
  | v => obs.1.testBit 3
  | x => obs.1.testBit 4
  | y => obs.1.testBit 5
  | t => if showTest then obs.2 else obs.1 == 15 || (obs.1 == 0 && !obs.2)
  | r => if showTest then obs.1 == 0 && !obs.2 else obs.2

theorem recover_all (flag : Bool) (c : Cut) (evt : Event) :
    readMask flag (more flag c) evt = (physical c evt).isSome := by
  cases c with
  | base j => cases j <;> cases flag <;> cases evt <;> rfl
  | both => cases flag <;> cases evt <;> rfl

theorem direct_ok (flag : Bool) :
    Certificate (direct flag) (fun c s => c = s) := by
  refine ⟨rfl,?_,?_⟩
  · rintro _ _ rfl
    rfl
  · rintro c _ rfl evt d edge
    exact ⟨d,edge,rfl⟩

theorem visit (flag : Bool) (c : Cut) : Reach (direct flag) c c := by
  have ha : Reach (direct flag) (base ca) (base ca) := .fire (a:=a) .start rfl rfl
  have ht : Reach (direct flag) (base ct) (base ct) := .fire (a:=t) .start rfl rfl
  cases c with
  | both => exact .fire (a:=b) ha rfl rfl
  | base i =>
    cases i with
    | start => exact .start
    | ca => exact ha
    | cb => exact .fire (a:=b) .start rfl rfl
    | cu => exact .fire (a:=u) .start rfl rfl
    | cv => exact .fire (a:=v) .start rfl rfl
    | ct => exact ht
    | cut => exact .fire (a:=u) ht rfl rfl
    | cvt => exact .fire (a:=v) ht rfl rfl

theorem nine (flag : Bool) : Packing (direct flag) Cut := by
  refine ⟨id,fun c => ⟨c,visit flag c⟩,?_⟩
  intro i j ne
  change Test (direct flag) i j
  simp only [Test,direct]
  cases i with
  | both =>
    cases j with
    | both => exact False.elim (ne rfl)
    | base j => cases j <;> cases flag <;> exact Or.inl (by decide)
  | base i =>
    cases j with
    | both => cases i <;> cases flag <;> exact Or.inl (by decide)
    | base j =>
      have diff : i ≠ j := fun eq => ne (congrArg base eq)
      rcases unique_test false i j diff with ds | ⟨evt,p,q,e,g,ds⟩
      · exact Or.inl fun eq => ds (congrArg Prod.fst eq)
      · exact Or.inr ⟨evt,p,q,e,g,fun eq => ds (congrArg Prod.fst eq)⟩

theorem extra_width (flag : Bool) : Exact (direct flag) Unit where
  upper c := ⟨fun _ => (),fun _ _ h k _ =>
    (least _ (direct_ok flag) c _ h).symm.trans (least _ (direct_ok flag) c _ k)⟩
  lower := ⟨both,fun _ => both,fun _ => visit flag both,fun _ _ _ => Subsingleton.elim _ _⟩

theorem attainment (flag : Bool) (n : Nat) :
    let X := repeatDevice (direct flag) n
    Correct X ∧ AllUsed X ∧ Exact X (Word Unit n) :=
  ⟨correct_repeat (sound _ (direct_ok flag)) n,
   used_repeat (D:=direct flag) (fun c => ⟨c,visit flag c⟩) n,
   exact_repeat (extra_width flag) n⟩

theorem extra_minimum {T : Type} (flag : Bool) (n : Nat)
    (H : Device (Word Cut n) T (Tags Event n) (Word (Nat × Bool) n))
    (plant : SamePlant (repeatDevice (direct flag) n) H) (ok : Correct H) :
    ∃ f : Word Cut n → T, (∀ i, ∃ c, Reach H c (f i)) ∧ ∀ i j, f i = f j → i = j :=
  packing_lower (packing_repeat (nine flag) n) plant ok

#print axioms recover_all
#print axioms direct_ok
#print axioms visit
#print axioms nine
#print axioms extra_width
#print axioms attainment
#print axioms extra_minimum
end ControllerAudit.Product.Optimal
