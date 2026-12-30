import NamedFork
import SwapCharacter
namespace Spectrum.History.Counter

namespace RealFork
variable {X Y Q I : Type} {R : Relation X Y Q}

def Row (R : Relation X Y Q) (H : X → Prop) (y : Y) (q : Q) :=
  ∀ x, H x → R x y q
def Col (R : Relation X Y Q) (x : X) (K : Y → Prop) (q : Q) :=
  ∀ y, K y → R x y q
def Extend (H : X → Prop) (a : X) := fun x => H x ∨ x = a

theorem meet {H K x q} (r : Row R H x q) (c : Col R K (fun y => y = x) q) :
    Face R (Extend H K) := by
  refine ⟨x,q,?_⟩
  rintro a (e|rfl)
  · exact r _ e
  · exact c _ rfl

/-- All pivots with one common type have the same two pools of incompatible witnesses. -/
def Sides (R : Relation X Y Q) (A : Y → Prop) (w : Bool → Y) :=
  ∀ x y q, A y → R x y q → ∃ s, R x (w s) q

def NoMix (R : Relation X Y Q) (w : Bool → Y) :=
  ∀ x t q a b, R x (w a) q → R t (w b) q → a = b

theorem rendezvous {H x y z q A w}
    (h : Row R H y q) (v : R x z q)
    (p : Sides R A w) (d : NoMix R w) (l : A y) (r : A z) :
    ∃ s, Row R (Extend H x) (w s) q := by
  obtain ⟨s,f⟩ := p _ _ _ r v
  refine ⟨s,?_⟩
  rintro t (e|rfl)
  · obtain ⟨b,g⟩ := p _ _ _ l (h t e)
    have be := d _ _ _ _ _ g f
    subst b
    exact g
  · exact f

theorem diagonal {H x y z q A w y' z'} (h : Row R H y q) (v : R x z q)
    (p : Sides R A w) (d : NoMix R w) (l : A y') (r : A z')
    (m : Q → Q) (f : ∀ t s, R t y s → R t y' (m s)) (g : ∀ t s, R t z s → R t z' (m s)) :
    Face R (Extend H x) := by
  obtain ⟨s,a⟩ := rendezvous (H := H) (y := y') (x := x) (q := m q)
    (fun t e => f t _ (h t e)) (g _ _ v) p d l r
  exact ⟨w s,m q,a⟩

/-- A directed row transported to its endpoint fixes the class of its exterior points. -/
def InSlice (R : Relation X Y Q) (H : X → Prop) (P : Y → Q) :=
  ∃ d : Q → Q, ∀ y q, Row R H y q → P y = d q

theorem slice_collision {H P y z q} (r : Row R H y q) (s : Row R H z q)
    (d : InSlice R H P) : P y = P z := by
  obtain ⟨f,e⟩ := d
  exact (e _ _ r).trans (e _ _ s).symm

theorem via_anchor {H y z q y' z' u}
    (h : Row R H y q) (v : R u z q) (m : Q → Q)
    (f : ∀ t s, R t y s → R t y' (m s)) (g : ∀ s, R u z s → R u z' (m s))
    (force : ∀ s, Row R H y' s → ¬R u z' s) : False :=
  force _ (fun t e => f _ _ (h t e)) (g _ v)

/-- The private point takes the column to a fork; a simultaneous row
    forces the entire column into an excluded section. -/
theorem crossed {H K x y q u a v} (h : Row R H y q) (k : Col R x K q) (ha : H a)
    (m : Q → Q) (f : ∀ t s, R x t s → R u t (m s))
    (g : ∀ s, R a y s → R v y (m s)) (ok : K y)
    (P : Bool → Y → Q) (covers : ∀ t s, R u t s → ∃ c, P c t = s)
    (apart : ∀ {t z c b}, P c t = P b z → c = b)
    (b : Bool) (mate : ∀ s, R u y s → R v y s → P b y = s)
    (absent : ¬ ∃ s, ∀ t, K t → P b t = s) : False := by
  have c : Col R u K (m q) := fun t l => f _ _ (k _ l)
  have e := mate _ (c _ ok) (g _ (h _ ha))
  apply absent
  refine ⟨m q,?_⟩
  intro t l
  obtain ⟨j,d⟩ := covers _ _ (c _ l)
  have jb := apart (d.trans e.symm)
  subst j
  exact d

open scoped Classical
/-- At most two local tags have to be discarded for each extra maximal face. -/
theorem loss (tags : List I) (del : List (I → Bool))
    (w : ∀ f ∈ del, (tags.filter f).length ≤ 2) :
    tags.length ≤ (tags.filter (fun i => !(del.any fun f => f i))).length + 2*del.length := by
  induction del with
  | nil =>
    have hh : tags.filter (fun _ => true) = tags := by
      clear w
      induction tags <;> simp_all
    simp [hh]
  | cons f T ih =>
    have g := ih (fun p hp => w p (by simp [hp]))
    have b := w f (by simp)
    have u : ∀ s : List I, (s.filter (fun i => !(T.any fun f => f i))).length ≤
        (s.filter (fun i => !((f::T).any fun p => p i))).length + (s.filter f).length := by
      intro s
      induction s with
      | nil => simp
      | cons x s hs =>
        cases a : f x <;> cases z : T.any (fun p => p x) <;>
          simp only [List.filter_cons,List.length_cons,List.any_cons,a,z,Bool.not_false,
            Bool.not_true,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false] at * <;> omega
    have v := u tags
    rw [List.length_cons]
    omega

theorem account {bank o h v : List Q} {e t : Nat} {p : Bool}
    (full : (o ++ h ++ v).Nodup) (stock : o ++ h ++ v ⊆ bank)
    (a : if p then 2604 ≤ o.length else 2100+20*e ≤ o.length)
    (b : 10*t ≤ h.length) (c : if p then 120 ≤ v.length else 60 ≤ v.length)
    (n : if p then 116 ≤ t else 106 ≤ t+2*e) :
    widthPrice true p 0 0 ≤ bank.length := by
  have f := full.length_le_of_subset stock
  simp only [List.length_append] at f
  cases p <;> simp [widthPrice] at * <;> omega

end RealFork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.RealFork.meet
#print axioms Spectrum.History.Counter.RealFork.rendezvous
#print axioms Spectrum.History.Counter.RealFork.diagonal
#print axioms Spectrum.History.Counter.RealFork.slice_collision
#print axioms Spectrum.History.Counter.RealFork.via_anchor
#print axioms Spectrum.History.Counter.RealFork.crossed
#print axioms Spectrum.History.Counter.RealFork.loss
#print axioms Spectrum.History.Counter.RealFork.account
