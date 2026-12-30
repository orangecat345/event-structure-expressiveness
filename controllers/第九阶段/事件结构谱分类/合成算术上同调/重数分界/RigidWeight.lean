import Std
namespace Spectrum.History.Counter

namespace Rigid
set_option maxHeartbeats 1000000
variable {G : Type} [Add G] [Zero G]
  [Std.Associative (· + · : G → G → G)]
  [Std.Commutative (· + · : G → G → G)]
  [Std.LawfulLeftIdentity (· + · : G → G → G) 0]
  [Std.LawfulRightIdentity (· + · : G → G → G) 0]

omit [Zero G] [Std.Commutative (· + · : G → G → G)]
    [Std.LawfulLeftIdentity (· + · : G → G → G) 0]
    [Std.LawfulRightIdentity (· + · : G → G → G) 0] in
private theorem assocG (a b c : G) : a+b+c=a+(b+c) := by ac_rfl

omit [Std.Associative (· + · : G → G → G)] [Std.Commutative (· + · : G → G → G)]
    [Std.LawfulRightIdentity (· + · : G → G → G) 0] in
@[simp] private theorem zeroL (a : G) : 0+a=a := Std.LawfulLeftIdentity.left_id (op:= (· + ·)) a

omit [Std.Associative (· + · : G → G → G)] [Std.Commutative (· + · : G → G → G)]
    [Std.LawfulLeftIdentity (· + · : G → G → G) 0] in
@[simp] private theorem zeroR (a : G) : a+0=a := Std.LawfulRightIdentity.right_id (op:= (· + ·)) a

def Linear (a : Nat → G) := a 0 = 0 ∧ ∀ i j : Nat, a (i+j)=a i+a j
def Cancel (G : Type) [Add G] := ∀ x y z : G, x+y=x+z → y=z
def Inj (a b c : Nat → G) (A B C : Nat) : Prop :=
  ∀ i j k x y z : Nat, i≤A → j≤B → k≤C → x≤A → y≤B → z≤C →
    a i+b j+c k=a x+b y+c z → i=x ∧ j=y ∧ k=z

omit [Std.LawfulLeftIdentity (· + · : G → G → G) 0]
    [Std.LawfulRightIdentity (· + · : G → G → G) 0] in
theorem factors {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    (d : G) {i j k : Nat} (ha : d+a i=b 1+c 1)
    (hb : d+b j=a 1+c 1) (hc : d+c k=a 1+b 1) (can : Cancel G) :
    d+a (i+1)=a 1+b 1+c 1 ∧ a (i+1)=b (j+1) ∧ a (i+1)=c (k+1) := by
  have e : d+a (i+1)=a 1+b 1+c 1 := by
    rw [L.2,← assocG,ha]; ac_rfl
  refine ⟨e,can d _ _ ?_,can d _ _ ?_⟩
  · rw [e,M.2,← assocG d,hb]; ac_rfl
  · rw [e,N.2,← assocG d,hc]

omit [Std.Associative (· + · : G → G → G)] [Std.Commutative (· + · : G → G → G)] in
theorem only_one {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    {A B C i j : Nat} (I : Inj a b c A B C)
    (p : i < A) (q : j < B) (eq : a (i+1)=b (j+1)) : False := by
  have t := I (i+1) 0 0 0 (j+1) 0 p (by omega) (by omega) (by omega) q (by omega)
    (by simp [L.1,M.1,N.1,eq])
  omega

omit [Std.LawfulLeftIdentity (· + · : G → G → G) 0] in
/-- A count just beyond the a-axis cannot be represented in the box
    by a point using even one a. -/
theorem outside {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    {A B C x y z : Nat} (I : Inj a b c A B C) (can : Cancel G)
    (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (h : a (A+1)=a x+b y+c z) : x=0 := by
  cases x with
  | zero => rfl
  | succ x =>
    have e : a A+b 0+c 0=a x+b y+c z := by
      rw [M.1,N.1,zeroR,zeroR]
      apply can (a 1)
      rw [L.2 A,L.2 x] at h
      calc
        a 1+a A = a A+a 1 := by ac_rfl
        _ = a x+a 1+b y+c z := h
        _ = _ := by ac_rfl
    have t := I A 0 0 x y z (by omega) (by omega) (by omega) (by omega) hy hz e
    omega

omit [Zero G] [Std.LawfulLeftIdentity (· + · : G → G → G) 0]
    [Std.LawfulRightIdentity (· + · : G → G → G) 0] in
theorem cyclic {a b c : Nat → G} {A B C : Nat}
    (i : Inj a b c A B C) : Inj b c a B C A := by
  intro u v w x y z hu hv hw hx hy hz eq
  have h := i w u v z x y hw hu hv hz hx hy (by
    calc
      a w+b u+c v=b u+c v+a w := by ac_rfl
      _=b x+c y+a z := eq
      _=_ := by ac_rfl)
  exact ⟨h.2.1,h.2.2,h.1⟩

omit [Std.LawfulLeftIdentity (· + · : G → G → G) 0] in
/-- If all three coordinates overshoot, matching (1,1,1) makes the
    whole box plus d equal to the empty cut. -/
theorem all_long {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    {A B C x y z : Nat} (I : Inj a b c A B C) (can : Cancel G)
    (d : G) (E : d+a (A+1)=a 1+b 1+c 1)
    (ab : a (A+1)=b (B+1)) (ac : a (A+1)=c (C+1))
    (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (matched : d+(a x+b y+c z)=a 1+b 1+c 1) :
    d+(a A+b B+c C)=0 := by
  have e := can d _ _ (E.trans matched.symm)
  have u := outside L M N I can hx hy hz e
  have v := outside M N L (cyclic I) can hy hz hx (by rw [← ab,e];ac_rfl)
  have w := outside N L M (cyclic (cyclic I)) can hz hx hy (by rw [← ac,e];ac_rfl)
  subst x; subst y; subst z
  simp [L.1,M.1,N.1] at e
  calc
    d+(a A+b B+c C) = d+(a (A+1)+0)+(a A+b B+c C) := by rw [e];simp
    _ = a 1+b 1+c 1+(a A+b B+c C) := by simp [E]
    _ = (a A+a 1)+(b B+b 1)+(c C+c 1) := by ac_rfl
    _ = 0 := by rw [← L.2, ← M.2, ← N.2,← ab,← ac,e];simp

omit [Std.LawfulLeftIdentity (· + · : G → G → G) 0]
    [Std.LawfulRightIdentity (· + · : G → G → G) 0] in
/-- With a short axis a, the other two matches fix the code of
    d together with all b and c. -/
theorem opposite {a b c : Nat → G} (L : Linear a) (_M : Linear b) (N : Linear c)
    {i B C : Nat} (d : G) (hb : d+b B=a 1+c 1)
    (ac : a (i+1)=c (C+1)) :
    d+(b B+c C)=a (i+2) := by
  calc
    d+(b B+c C)=d+b B+c C := by ac_rfl
    _ = a 1+(c C+c 1) := by rw [hb];ac_rfl
    _ = a (i+2) := by rw [← N.2,← ac, show i+2=i+1+1 from rfl, L.2 (i+1) 1];ac_rfl

theorem singleton {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    {A B C i : Nat} (I : Inj a b c A B C) (can : Cancel G)
    (d : G) (short : i<A)
    (ha : d+a i=b 1+c 1) (opp : d+(b B+c C)=a (i+2))
    (sep : ∀ t≤A, d+(b B+c C)≠a t)
    (incomp : ∀ y≤B, ∀ z≤C, d+(b B+c C)≠b y+c z)
    (match_two : 2≤A → ∃ x y z, x≤A ∧ y≤B ∧ z≤C ∧ d+(a x+b y+c z)=a 2+b 1+c 1) :
    A=1 ∧ i=0 ∧ d=b 1+c 1 := by
  have h : i+2=A+1 := by
    have no : ¬i+2≤A := fun t => sep _ t opp
    omega
  have small : A<2 := by
    apply Nat.lt_of_not_ge
    intro many
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := match_two many
    have r : a (A+1)=a x+b y+c z := by
      apply can d
      calc
        d+a (A+1) = d+(a i+a 2) := by rw [← L.2,h]
        _ = a 2+b 1+c 1 := by rw [← assocG,ha];ac_rfl
        _ = _ := e.symm
    have o := outside L M N I can hx hy hz r
    subst x
    rw [L.1, zeroL] at r
    apply incomp y hy z hz
    rw [opp,h,r]
  have s : i=0 := by omega
  subst i
  rw [L.1,zeroR] at ha
  exact ⟨by omega,rfl,ha⟩
omit [Std.Associative (· + · : G → G → G)] [Std.Commutative (· + · : G → G → G)] in
/-- The first coincidence on the two rays happens precisely at the
    proposed modulus. An earlier one would already collide in the box. -/
theorem primitive {a b c : Nat → G} (L : Linear a) (M : Linear b) (N : Linear c)
    {A B C p q g : Nat} (I : Inj a b c A B C)
    (hp : 0<p) (hq : 0<q) (ub : g*p=B+1) (uc : g*q=C+1)
    (e : b (B+1)=c (C+1)) :
    b (g*p)=c (g*q) ∧ ∀ t, 0<t → t<g → b (t*p)≠c (t*q) := by
  refine ⟨by rw [ub,uc,e], ?_⟩
  intro t ht hg w
  have u := Nat.mul_lt_mul_of_pos_right hg hp
  have v := Nat.mul_lt_mul_of_pos_right hg hq
  have r := Nat.mul_pos ht hp
  have s := I 0 (t*p) 0 0 0 (t*q) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp [L.1,M.1,N.1,w])
  omega
end Rigid
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Rigid.factors
#print axioms Spectrum.History.Counter.Rigid.only_one
#print axioms Spectrum.History.Counter.Rigid.outside
#print axioms Spectrum.History.Counter.Rigid.cyclic
#print axioms Spectrum.History.Counter.Rigid.all_long
#print axioms Spectrum.History.Counter.Rigid.opposite
#print axioms Spectrum.History.Counter.Rigid.singleton
#print axioms Spectrum.History.Counter.Rigid.primitive
