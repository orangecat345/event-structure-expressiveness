import Std
namespace Spectrum.History.Counter

namespace Fork

abbrev P := Option Bool
abbrev Cube (Q : Type) := P → P → P → Q → Prop
variable {Q : Type} {R : Cube Q}

def rev (R : Cube Q) : Cube Q := fun x y z q => R y x z q

/-- One fixed triple of modes. Flip the Y bit locally to make D = 0.
    Only the two cuts **r and *** use the width hypothesis. -/
structure Local (R : Cube Q) : Prop where
  ux : ∀ {x x' : Bool} {y z y' z' q}, R x y z q → R x' y' z' q → x=x'
  uy : ∀ {y y' : Bool} {x z x' z' q}, R x y z q → R x' y' z' q → y=y'
  uz : ∀ {z z' : Bool} {x y x' y' q}, R x y z q → R x' y' z' q → z=z'
  wx : ∀ q, ∃ p, ∀ x y z, R x y z q → R none y z p
  wy : ∀ q, ∃ p, ∀ x y z, R x y z q → R x none z p
  wz : ∀ q, ∃ p, ∀ x y z, R x y z q → R x y none p
  cx : ∀ (x : Bool) y z, ∃ q, R x y z q ∧ R none y z q
  cy : ∀ x (y : Bool) z, ∃ q, R x y z q ∧ R x none z q
  cz : ∀ x y (z : Bool), ∃ q, R x y z q ∧ R x y none q
  full : ∀ z (s : Bool), ∃ q, R none none z q ∧ R s none z q ∧ R none s z q
  pair : ∀ {s t : Bool} {z q}, R none none z q → R s none z q → R none t z q → s=t
  cap : ∀ {z a b c d}, R none none z a → R none none z b →
    R none none z c → R none none z d → a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d

theorem flip (H : Local R) : Local (rev R) where
  ux := H.uy
  uy := H.ux
  uz := fun a b => H.uz a b
  wx q := by
    obtain ⟨p,h⟩ := H.wy q
    exact ⟨p,fun x y z => h y x z⟩
  wy q := by
    obtain ⟨p,h⟩ := H.wx q
    exact ⟨p,fun x y z => h y x z⟩
  wz q := by
    obtain ⟨p,h⟩ := H.wz q
    exact ⟨p,fun x y z => h y x z⟩
  cx x y z := H.cy y x z
  cy x y z := H.cx y x z
  cz x y z := H.cz y x z
  full z s := by
    obtain ⟨q,u,v,w⟩ := H.full z s
    exact ⟨q,u,w,v⟩
  pair a b c := (H.pair a c b).symm
  cap a b c d := H.cap a b c d

def Paired (R : Cube Q) (z : P) (q : Q) : Prop :=
  ∃ s : Bool, R s none z q ∧ R none s z q

theorem spare (H : Local R) {z p q} (u : R none none z p) (v : R none none z q)
    (a : ¬Paired R z p) (b : ¬Paired R z q) : p=q := by
  obtain ⟨m,M,U,V⟩ := H.full z false
  obtain ⟨n,N,W,T⟩ := H.full z true
  have am : Paired R z m := ⟨false,U,V⟩
  have an : Paired R z n := ⟨true,W,T⟩
  have mn : m ≠ n := by rintro rfl; exact Bool.false_ne_true (H.ux U W)
  have := H.cap u v M N
  grind

def Thick (R : Cube Q) (r x : Bool) : Prop :=
  ∃ q z, R none none none q ∧ R none none r q ∧ R x none z q

def Lower (R : Cube Q) (r x : Bool) : Prop :=
  ∃ q, R x none r q ∧ R none none r q ∧ R x none none q

def Mark (R : Cube Q) (r x : Bool) : Prop :=
  Thick R r x ∨ ((¬∃ y, Thick R r y) ∧ Lower R r x)

def Thin (R : Cube Q) (r : Bool) : Prop := ∀ a b, Thick R r a → Thick R r b → a=b

def Void (R : Cube Q) (r : Bool) : Prop := ¬ ∃ x, Mark R r x

theorem thick_lift (H : Local R) {r x : Bool} {q y t v w}
    (a : R none y none q) (b : R none t r q) (c : R x v w q) : Thick R r x := by
  obtain ⟨p,f⟩ := H.wy q
  exact ⟨p,w,f _ _ _ a,f _ _ _ b,f _ _ _ c⟩

theorem simultaneous (H : Local R) {s t : Bool} {q a b c}
    (x : R none none a q) (y : R s none b q) (z : R none t c q) : s=t := by
  obtain ⟨p,f⟩ := H.wz q
  exact H.pair (f _ _ _ x) (f _ _ _ y) (f _ _ _ z)

theorem thick_match (H : Local R) {r s t : Bool} (A : Thin R r) (B : Thin (rev R) r)
    (a : Thick R r s) (b : Thick (rev R) r t) : s=t := by
  obtain ⟨p,z,c,d,e⟩ := a
  obtain ⟨q,w,f,g,h⟩ := b
  by_cases l : Paired R none p
  · obtain ⟨i,u,v⟩ := l
    exact (H.ux e u).trans (B i t ⟨p,none,c,d,v⟩ ⟨q,w,f,g,h⟩)
  by_cases m : Paired R none q
  · obtain ⟨i,u,v⟩ := m
    exact (A s i ⟨p,z,c,d,e⟩ ⟨q,none,f,g,u⟩).trans (H.uy v h)
  have eq := spare H c f l m
  subst q
  exact simultaneous H c e h

theorem lower_forces (H : Local R) {r s : Bool}
    (a : ¬∃ t, Thick R r t) (b : Lower R r s) : Thick (rev R) r s := by
  obtain ⟨p,x,c,w⟩ := b
  obtain ⟨q,d,e⟩ := H.cz none none r
  have n : ¬Paired R r q := by
    rintro ⟨t,u,_⟩
    exact a ⟨t,q,r,e,d,u⟩
  have m : Paired R r p := by
    apply Classical.byContradiction
    intro l
    have := spare H c d l n
    subst q
    exact a ⟨s,p,r,e,c,x⟩
  obtain ⟨i,u,v⟩ := m
  have := H.ux x u
  subst i
  obtain ⟨k,g⟩ := H.wx p
  exact ⟨k,r,g _ _ _ w,g _ _ _ c,g _ _ _ v⟩

theorem mark_match (H : Local R) {r s t : Bool} (A : Thin R r) (B : Thin (rev R) r)
    (a : Mark R r s) (b : Mark (rev R) r t) : s=t := by
  rcases a with a | ⟨i,a⟩ <;> rcases b with b | ⟨j,b⟩
  · exact thick_match H A B a b
  · exact A s t a (lower_forces (flip H) j b)
  · exact B s t (lower_forces H i a) b
  · exact False.elim (j ⟨s,lower_forces H i a⟩)

theorem mark_unique (H : Local R) {r s t : Bool} (A : Thin R r) (B : Thin (rev R) r)
    (a : Mark R r s) (b : Mark R r t) : s=t := by
  rcases a with a | ⟨i,a⟩ <;> rcases b with b | ⟨j,b⟩
  · exact A s t a b
  · exact False.elim (j ⟨s,a⟩)
  · exact False.elim (i ⟨t,b⟩)
  · exact B s t (lower_forces H i a) (lower_forces H j b)

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.flip
#print axioms Spectrum.History.Counter.Fork.spare
#print axioms Spectrum.History.Counter.Fork.thick_lift
#print axioms Spectrum.History.Counter.Fork.simultaneous
#print axioms Spectrum.History.Counter.Fork.thick_match
#print axioms Spectrum.History.Counter.Fork.lower_forces
#print axioms Spectrum.History.Counter.Fork.mark_match
#print axioms Spectrum.History.Counter.Fork.mark_unique
