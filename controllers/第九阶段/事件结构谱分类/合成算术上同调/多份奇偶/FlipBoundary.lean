import Std
namespace Spectrum.History.Counter
namespace Spokes
namespace BoundaryTheory
variable {I : Type} (E : I → I → Prop)

inductive Reach : I → I → Prop
| refl (x : I) : Reach x x
| edge {x y : I} : E x y → Reach x y
| symm {x y : I} : Reach x y → Reach y x
| trans {x y z : I} : Reach x y → Reach y z → Reach x z

def ConstantOnEdges (w : I → Bool) := ∀ x y, E x y → w x = w y

def test (w : I → Bool) : List I → Bool
| [] => false
| x :: xs => w x ^^ test w xs

theorem constantOnPath (w : I → Bool) (h : ConstantOnEdges E w)
    {x y : I} (p : Reach E x y) : w x = w y := by
  induction p with
  | refl => rfl
  | edge e => exact h _ _ e
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem insert (w : I → Bool) (x : I) (s t : List I) :
    test w (s ++ x :: t) = (w x ^^ test w (s ++ t)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.cons_append, test, ih]
    cases w a <;> cases w x <;> cases test w (s++t) <;> decide

/-- A finite mod-two chain paired inside each connected component.
    A path between paired vertices supplies the boundary of an edge chain. -/
inductive Paired : List I → Prop
| nil : Paired []
| head {x y : I} {s t : List I} :
    Reach E x y → Paired (s ++ t) → Paired (x :: (s ++ y :: t))

theorem pairedZero (w : I → Bool) (h : ConstantOnEdges E w)
    {v : List I} (p : Paired E v) : test w v = false := by
  induction p with
  | nil => rfl
  | @head x y s t xy _ ih =>
    rw [test, insert, ih, constantOnPath E w h xy]
    cases w y <;> decide

theorem findTrue (w : I → Bool) (l : List I) (h : test w l = true) :
    ∃ s y t, l = s ++ y :: t ∧ w y = true := by
  induction l with
  | nil => simp [test] at h
  | cons x xs ih =>
    cases wx : w x with
    | true => exact ⟨[],x,xs,rfl,wx⟩
    | false =>
      simp [test,wx] at h
      obtain ⟨s,y,t,eq,wy⟩ := ih h
      exact ⟨x::s,y,t,by rw [eq,List.cons_append],wy⟩

theorem dualDetect (l : List I)
    (all : ∀ w, ConstantOnEdges E w → test w l = false) : Paired E l := by
  classical
  match l with
  | [] => exact .nil
  | x :: xs =>
    let w := fun y => decide (Reach E x y)
    have ok : ConstantOnEdges E w := by
      intro y z e
      have h : Reach E x y ↔ Reach E x z :=
        ⟨fun p => .trans p (.edge e), fun p => .trans p (.symm (.edge e))⟩
      simp only [w,h]
    have hx : w x = true := decide_eq_true (Reach.refl x)
    have tx := all w ok
    have hit : test w xs = true := by
      rw [test, hx] at tx
      cases a : test w xs <;> simp [a] at tx ⊢
    obtain ⟨s,y,t,eq,wy⟩ := findTrue w xs hit
    have p : Reach E x y := of_decide_eq_true wy
    rw [eq]
    apply Paired.head p
    apply dualDetect (s ++ t)
    intro u hu
    have k := all u hu
    rw [eq,test,insert,constantOnPath E u hu p] at k
    cases a : u y <;> cases b : test u (s ++ t) <;> simp [a,b] at k ⊢
termination_by l.length
decreasing_by simp_all <;> omega

theorem pairingCriterion (l : List I) :
    Paired E l ↔ ∀ w, ConstantOnEdges E w → test w l = false := by
  exact ⟨fun p w h => pairedZero E w h p,dualDetect E l⟩

end BoundaryTheory
end Spokes
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.constantOnPath
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.insert
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.pairedZero
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.findTrue
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.dualDetect
#print axioms Spectrum.History.Counter.Spokes.BoundaryTheory.pairingCriterion
