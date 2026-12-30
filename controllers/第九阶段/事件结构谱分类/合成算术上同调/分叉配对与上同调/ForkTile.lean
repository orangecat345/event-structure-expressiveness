import ForkPrice
namespace Spectrum.History.Counter

namespace Fork
open scoped Classical

/-- Same row/column labels at every exterior mode; raw signs before local renaming. -/
structure Side where
  rim : Bool → Bool → Prop
  lab : Bool → Bool → Prop
  exclusive : (rim false false ∧ rim false true) → (rim true false ∧ rim true true) → False
  keep : ∀ r s, rim r s → lab r s

def Wide (x : Side) (r : Bool) : Prop := x.rim r false ∧ x.rim r true
def Blank (x : Side) (r : Bool) : Prop := ¬∃ s, x.lab r s

def cellCost (a b : Nat) := 11+a+b
noncomputable def tax (P : Prop) : Nat := if P then 3 else 0

structure Tile (x y : Side) (d : Bool) (cost : Nat) (good : Prop) : Prop where
  cross : ∀ r t, Wide x r → Wide y t → r=t
  right : ∀ r, Wide x r → ∀ a, ∃ b, y.rim b a
  left : ∀ r, Wide y r → ∀ a, ∃ b, x.rim b a
  hit : good → ∀ r, ¬ Blank x r ∧ ¬ Blank y r
  align : ∀ r, ¬Wide x r → ¬Wide y r → ∀ s t, x.lab r s → y.lab r t → d=(s ^^ t)
  budget : ∀ r, ¬Wide x r → ¬Wide y r → cellCost (tax (Blank x r)) (tax (Blank y r)) ≤ cost

theorem transposed {x y d cost good} (H : Tile x y d cost good) : Tile y x d cost good where
  cross := fun _ _ a b => (H.cross _ _ b a).symm
  right := H.left
  left := H.right
  hit := fun h r => (H.hit h r).symm
  align := fun r a b s t p q => (H.align r b a t s q p).trans (Bool.xor_comm t s)
  budget := by
    intro r a b
    have k := H.budget r b a
    unfold cellCost at *
    omega

variable {Q : Type} {R : Cube Q} {L : List Q}

def Sound (R : Cube Q) (x : Side) (d : Bool) :=
  (∀ r s, x.rim r s ↔ Thick R r (s ^^ d)) ∧
  (∀ r s, x.lab r s ↔ Mark R r (s ^^ d))

theorem no_twice (H : Local R) (A : Double R false) (B : Double R true) : False := by
  obtain ⟨a,_,u,v,w⟩ := A.1
  obtain ⟨b,_,i,j,k⟩ := A.2
  obtain ⟨c,_,l,m,n⟩ := B.1
  obtain ⟨d,_,o,p,q⟩ := B.2
  rcases H.cap u i l o with f|f|f|f|f|f
  · subst b; exact Bool.false_ne_true (H.ux w k)
  · subst c; exact Bool.false_ne_true (H.uz v m)
  · subst d; exact Bool.false_ne_true (H.uz v p)
  · subst c; exact Bool.false_ne_true (H.uz j m)
  · subst d; exact Bool.false_ne_true (H.uz j p)
  · subst d; exact Bool.false_ne_true (H.ux n q)

theorem side_exists (H : Local R) (d : Bool) : ∃ x, Sound R x d := by
  let x : Side := {
    rim := fun r s => Thick R r (s ^^ d)
    lab := fun r s => Mark R r (s ^^ d)
    keep := fun _ _ h => Or.inl h
    exclusive := by
      intro p q
      cases d
      · exact no_twice H p q
      · exact no_twice H p.symm q.symm }
  exact ⟨x,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

def Good (R : Cube Q) := ∀ (r : Bool) q, Bridge R r q → Paired R none q

theorem wide_iff {x d} (h : Sound R x d) (r : Bool) : Wide x r ↔ Double R r := by
  unfold Wide Double
  rw [h.1,h.1]
  cases d <;> simp [and_comm]

theorem blank_iff {x d} (h : Sound R x d) (r : Bool) : Blank x r ↔ Void R r := by
  unfold Blank Void
  constructor
  · rintro f ⟨s,g⟩
    exact f ⟨s ^^ d,(h.2 _ _).mpr (by simpa using g)⟩
  · rintro f ⟨s,g⟩
    exact f ⟨_,(h.2 _ _).mp g⟩

theorem cover_labels {x d} (H : Local R) (h : Sound (rev R) x d) {r : Bool}
    (A : Double R r) (s : Bool) : ∃ b, x.rim b s := by
  obtain ⟨b,p⟩ := double_cover H A (s ^^ d)
  exact ⟨b,(h.1 _ _).mpr p⟩

theorem tile_of_cube {x y d} (H : Local R) (S : Stock R L)
    (X : Sound R x false) (Y : Sound (rev R) y d) :
    Tile x y d L.length (Good R) where
  cross r t a b := no_crossing H ((wide_iff X r).mp a) ((wide_iff Y t).mp b)
  right r a := cover_labels H Y ((wide_iff X r).mp a)
  left r a := cover_labels (flip H) X ((wide_iff Y r).mp a)
  hit := by
    intro g r
    obtain ⟨q,u,v⟩ := H.cz none none r
    obtain ⟨s,w,t⟩ := g r q ⟨u,v⟩
    rw [blank_iff X,blank_iff Y]
    exact ⟨fun k => k ⟨s,Or.inl ⟨q,none,v,u,w⟩⟩,fun k => k ⟨s,Or.inl ⟨q,none,v,u,t⟩⟩⟩
  align := by
    intro r a b s t u v
    rw [wide_iff X,← narrow] at a
    rw [wide_iff Y,← narrow] at b
    have eq := mark_match H a b ((X.2 _ _).mp u) ((Y.2 _ _).mp v)
    cases s <;> cases t <;> cases d <;> simp_all only [Bool.xor_false,
       Bool.xor_true,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false]
  budget := by
    intro r a b
    rw [wide_iff X,← narrow] at a
    rw [wide_iff Y,← narrow] at b
    rw [blank_iff X,blank_iff Y]
    exact charge H S a b

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.transposed
#print axioms Spectrum.History.Counter.Fork.no_twice
#print axioms Spectrum.History.Counter.Fork.side_exists
#print axioms Spectrum.History.Counter.Fork.wide_iff
#print axioms Spectrum.History.Counter.Fork.blank_iff
#print axioms Spectrum.History.Counter.Fork.cover_labels
#print axioms Spectrum.History.Counter.Fork.tile_of_cube
