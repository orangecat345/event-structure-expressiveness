import Std
namespace Spectrum.History.Counter
namespace Visible

variable {S Z A B I : Type}

def Strong (u : B → Z → Z → Prop) : Prop :=
  ∀ P : Z → Prop, (∀ b x y, P x → u b x y → P y) → ∀ x, P x → ∀ y, P y

inductive Fibre (t : A → S → S → Prop) (u : B → Z → Z → Prop)
    (f : Z → A → I → I) (s : S) (z : Z) (i : I) : S → Z → I → Prop
  | root : Fibre t u f s z i s z i
  | action {a x y v j} : Fibre t u f s z i x v j → t a x y →
      Fibre t u f s z i y v (f v a j)
  | move {b x v w j} : Fibre t u f s z i x v j → u b v w →
      Fibre t u f s z i x w j

inductive Pooled (t : A → S → S → Prop) (f : Z → A → I → I)
    (s : S) (i : I) : S → I → Prop
  | root : Pooled t f s i s i
  | action {a x y j} (v : Z) : Pooled t f s i x j → t a x y →
      Pooled t f s i y (f v a j)

variable {t : A → S → S → Prop} {u : B → Z → Z → Prop} {f : Z → A → I → I}
  {s x : S} {z v : Z} {i j : I}

theorem forget (h : Fibre t u f s z i x v j) : Pooled t f s i x j := by
  induction h with
  | root => exact .root
  | action _ e ih => exact .action _ ih e
  | move _ _ ih => exact ih

theorem allLayers (conn : Strong u) (h : Fibre t u f s z i x v j) :
    ∀ w, Fibre t u f s z i x w j :=
  conn (fun w => Fibre t u f s z i x w j) (fun _ _ _ a b => .move a b) _ h

theorem liftReach (conn : Strong u) (h : Pooled t f s i x j) :
    ∀ w, Fibre t u f s z i x w j := by
  induction h with
  | root => exact allLayers conn .root
  | action a _ e ih => exact allLayers conn (.action (ih a) e)

theorem pooling (conn : Strong u) :
    Fibre t u f s z i x v j ↔ Pooled t f s i x j :=
  ⟨forget,fun h => liftReach conn h _⟩

def Target (H : I → S → Prop) (t : A → S → S → Prop) (a : A) (i j : I) :=
  ∀ x y, H i x → t a x y → H j y

inductive Candidate (H : I → S → Prop) (t : A → S → S → Prop)
    (s : S) (i : I) : S → I → Prop
  | root : Candidate H t s i s i
  | action {a x y j k} : Candidate H t s i x j → t a x y →
      Target H t a j k → Candidate H t s i y k

theorem pooledOnly {H : I → S → Prop} (law : ∀ v a j, Target H t a j (f v a j))
    (h : Pooled t f s i x j) : Candidate H t s i x j := by
  induction h with
  | root => exact .root
  | action v _ e ih => exact .action ih e (law v _ _)

theorem loadAll {H : I → S → Prop}
    (listed : ∀ a j k, (∃ x y, H j x ∧ t a x y) → Target H t a j k → ∃ v, f v a j = k)
    (start : H i s) (h : Candidate H t s i x j) :
    Pooled t f s i x j ∧ H j x := by
  induction h with
  | root => exact ⟨.root,start⟩
  | action _ e g ih =>
    obtain ⟨v,rfl⟩ := listed _ _ _ ⟨_,_,ih.2,e⟩ g
    exact ⟨.action v ih.1 e,g _ _ ih.2 e⟩

theorem preserved {H : I → S → Prop}
    (anti : ∀ i j, (∀ s, H i s → H j s) → i = j)
    (h : ∀ s, H i s → H j s) : i = j :=
  anti _ _ h

theorem overlapDifferent {S E : Type} {point : E → S → Prop} {layer : E → Z}
    (disjoint : ∀ a b, a ≠ b → layer a = layer b → ∀ x, point a x → ¬ point b x)
    {a b : E} {y : S} (d : a ≠ b) (p : point a y) (q : point b y) :
    layer a ≠ layer b :=
  fun w => disjoint a b d w y p q

end Visible
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Visible.forget
#print axioms Spectrum.History.Counter.Visible.allLayers
#print axioms Spectrum.History.Counter.Visible.liftReach
#print axioms Spectrum.History.Counter.Visible.pooling
#print axioms Spectrum.History.Counter.Visible.pooledOnly
#print axioms Spectrum.History.Counter.Visible.loadAll
#print axioms Spectrum.History.Counter.Visible.preserved
#print axioms Spectrum.History.Counter.Visible.overlapDifferent
