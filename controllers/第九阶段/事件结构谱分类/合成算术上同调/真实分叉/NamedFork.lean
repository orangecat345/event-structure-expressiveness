import Std
namespace Spectrum.History.Counter

namespace RealFork
variable {X Y Q I : Type}
abbrev Relation (X Y Q : Type) := X → Y → Q → Prop

/-- Every legal exterior move can carry an entire local support in one step.
    Here "move" may be a word chosen by its physical endpoints. -/
def Carry (R : Relation X Y Q) :=
  ∀ (y z : Y) (q : Q), ∃ r, ∀ x, R x y q → R x z r

def Face (R : Relation X Y Q) (H : X → Prop) :=
  ∃ y q, ∀ x, H x → R x y q

theorem everywhere {R : Relation X Y Q} (m : Carry R) {H} (h : Face R H) (z : Y) :
    ∃ r, ∀ x, H x → R x z r := by
  obtain ⟨y,q,u⟩ := h
  obtain ⟨r,v⟩ := m y z q
  exact ⟨r,fun x a => v x (u x a)⟩

def Narrow (R : Relation X Y Q) :=
  ∀ x y a b c, R x y a → R x y b → R x y c → a = b ∨ a = c ∨ b = c

/-- At a chosen exterior fork a code is one of two labels.
    Images of opposite sides are disjoint even at different X points. -/
structure Sections (R : Relation X Y Q) (y : Y) where
  lab : Bool → X → Q
  cover : ∀ x q, R x y q ↔ ∃ s, lab s x = q
  apart : ∀ {x z a b}, lab a x = lab b z → a = b

theorem from_pins {R : Relation X Y Q} {y : Y} (m : Narrow R)
    (q : Bool → X → Q) (h : ∀ b x, R x y (q b x))
    (dis : ∀ {x z a b}, q a x = q b z → a = b) :
    Nonempty (Sections R y) := by
  refine ⟨⟨q,?_,dis⟩⟩
  intro x s
  constructor
  · intro r
    rcases m _ _ _ _ _ (h false x) (h true x) r with e|e|e
    · cases dis e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  · rintro ⟨a,rfl⟩
    exact h a x

variable {R : Relation X Y Q} {y z : Y}

def InClass (P : Sections R y) (s : Bool) (H : X → Prop) :=
  ∃ q, ∀ x, H x → P.lab s x = q

theorem cover_class (P : Sections R y) (m : Carry R) {H}
    (h : Face R H) {u} (hu : H u) : ∃ s, InClass P s H := by
  obtain ⟨q,f⟩ := everywhere m h y
  obtain ⟨s,a⟩ := (P.cover _ _).mp (f _ hu)
  refine ⟨s,q,?_⟩
  intro x hx
  obtain ⟨t,b⟩ := (P.cover _ _).mp (f _ hx)
  have e := P.apart (b.trans a.symm)
  subst t
  exact b

theorem in_face (P : Sections R y) {s H} (h : InClass P s H) : Face R H := by
  obtain ⟨q,f⟩ := h
  exact ⟨y,q,fun x g => (P.cover _ _).mpr ⟨s,f x g⟩⟩

theorem matching {a b : Bool → Q} (h : ∀ s, ∃ t, a s = b t)
    (inj : ∀ {s t}, a s = a t → s = t) :
    ∃ d, ∀ s, a s = b (s ^^ d) := by
  obtain ⟨u,p⟩ := h false
  obtain ⟨v,t⟩ := h true
  have ne : u ≠ v := by
    intro f
    subst v
    cases inj (p.trans t.symm)
  refine ⟨u,?_⟩
  intro s
  cases u <;> cases v <;> cases s <;> first | exact p | exact t | exact (ne rfl).elim

def Own (P : Sections R y) (x w : X) (s : Bool) :=
  ∀ q, R x y q → R w y q → P.lab s x = q

theorem common_partner (P : Sections R y) (T : Sections R z) (m : Carry R)
    {x u w : X} {a b c : Bool}
    (e : P.lab a x = P.lab a w) (f : P.lab a u = P.lab a w)
    (h : Own T x w b) (k : Own T u w c) : b = c := by
  obtain ⟨r,d⟩ := m y z (P.lab a w)
  have rw := d _ ((P.cover _ _).mpr ⟨a,rfl⟩)
  have rx := d _ ((P.cover _ _).mpr ⟨a,e⟩)
  have ru := d _ ((P.cover _ _).mpr ⟨a,f⟩)
  exact T.apart ((h r rx rw).trans (k r ru rw).symm)

/-- Common deletions on subfaces may be partial. Only marked pairs have to survive. -/
def Route (P : Sections R y) (H : X → Prop) (u v : X) :=
  ∀ q, (∀ x, H x → R x y q) → ∃ r, R u y r ∧ R v y r ∧
    (∀ s t, H t → P.lab s t = q → ∃ x, P.lab s x = r)

theorem route_of_move (P : Sections R y) {H : X → Prop} {u v a b : X}
    (ha : H a) (hb : H b) (d : Q → Q)
    (f : ∀ q, R a y q → R u y (d q)) (g : ∀ q, R b y q → R v y (d q))
    (e : ∀ s, P.lab s u = d (P.lab s a)) : Route P H u v := by
  intro q k
  refine ⟨d q, f q (k _ ha),g q (k _ hb),?_⟩
  intro s t _ l
  obtain ⟨w,p⟩ := (P.cover _ _).mp (k _ ha)
  have sw := P.apart (l.trans p.symm)
  subst w
  exact ⟨u,(e _).trans (congrArg d p)⟩

theorem bridge (P : Sections R y) (m : Carry R)
    {H} (h : Face R H) {t} (ht : H t)
    {x w u v} (f : Route P H x w) (g : Route P H u v)
    {a b} (c : Own P x w a) (d : Own P u v b) : a = b := by
  obtain ⟨q,k⟩ := everywhere m h y
  obtain ⟨s,l⟩ := (P.cover _ _).mp (k _ ht)
  obtain ⟨r,rx,rw,fr⟩ := f _ k
  obtain ⟨p,pu,pv,gp⟩ := g _ k
  obtain ⟨_,hr⟩ := fr _ t ht l
  obtain ⟨_,hp⟩ := gp _ t ht l
  exact (P.apart ((c _ rx rw).trans hr.symm)).trans (P.apart (hp.trans (d _ pu pv).symm))

def Rigid (D : I → Y → Bool) (a b : I) :=
  ∀ y z, (D a y ^^ D b y) = (D a z ^^ D b z)

theorem rigid_of_equal (D : I → Y → Bool) {a b}
    (h : ∀ y z, D a y = D b y → D a z = D b z) : Rigid D a b := by
  intro i j
  have u : ∀ p q r t : Bool, (p = q → r = t) → (r = t → p = q) → (p ^^ q) = (r ^^ t) := by decide
  exact u _ _ _ _ (h i j) (h j i)

theorem chain {D : I → Y → Bool} {a b c} (h : Rigid D a b) (k : Rigid D b c) :
    Rigid D a c := by
  intro i j
  have u : ∀ p q r s t v : Bool, (p ^^ q) = (s ^^ t) → (q ^^ r) = (t ^^ v) →
      (p ^^ r) = (s ^^ v) := by decide
  exact u _ _ _ _ _ _ (h i j) (k i j)

theorem split_table {D : I → Y → Bool} (a : I) (z : Y)
    (h : ∀ i, Rigid D i a) :
    ∃ (g : I → Bool) (f : Y → Bool), ∀ i y, D i y = (g i ^^ f y) := by
  refine ⟨fun i => D i z ^^ D a z,D a,?_⟩
  intro i y
  have u : ∀ p q r s : Bool, (p ^^ q) = (r ^^ s) → p = ((r ^^ s) ^^ q) := by decide
  exact u _ _ _ _ (h i y z)

end RealFork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.RealFork.everywhere
#print axioms Spectrum.History.Counter.RealFork.from_pins
#print axioms Spectrum.History.Counter.RealFork.cover_class
#print axioms Spectrum.History.Counter.RealFork.in_face
#print axioms Spectrum.History.Counter.RealFork.matching
#print axioms Spectrum.History.Counter.RealFork.common_partner
#print axioms Spectrum.History.Counter.RealFork.route_of_move
#print axioms Spectrum.History.Counter.RealFork.bridge
#print axioms Spectrum.History.Counter.RealFork.rigid_of_equal
#print axioms Spectrum.History.Counter.RealFork.chain
#print axioms Spectrum.History.Counter.RealFork.split_table
