import ForkLocal
namespace Spectrum.History.Counter

namespace Fork
variable {Q : Type} {R : Cube Q} {L : List Q}

open scoped Classical
noncomputable def size (L : List Q) (A : Q → Prop) := L.countP (fun x => decide (A x))

theorem one {A : Q → Prop} {q : Q} (l : q ∈ L) (h : A q) : 1 ≤ size L A := by
  exact List.one_le_countP_iff.mpr ⟨q,l,decide_eq_true h⟩

theorem two {A : Q → Prop} {p q : Q} (l : p ∈ L) (k : q ∈ L) (d : p ≠ q)
    (h : A p) (g : A q) : 2 ≤ size L A := by
  unfold size
  rw [List.countP_eq_length_filter]
  have u : [p,q].Nodup := by simp [d]
  apply u.length_le_of_subset
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · simp [l,h]
  · simp [k,g]

theorem plus {A B C : Q → Prop} {a b : Nat} (p : a ≤ size L A) (q : b ≤ size L B)
    (f : ∀ x, A x → C x) (g : ∀ x, B x → C x) (d : ∀ x, A x → B x → False) :
    a+b ≤ size L C := by
  suffices size L A + size L B ≤ size L C from Nat.le_trans (Nat.add_le_add p q) this
  clear p q
  induction L with
  | nil => simp [size]
  | cons x L ih =>
    unfold size at *
    simp only [List.countP_cons,decide_eq_true_eq]
    by_cases u : A x
    · have v : ¬B x := d x u
      simp only [ite_eq_left u,ite_eq_right v,ite_eq_left (f x u)]
      omega
    · by_cases v : B x
      · simp only [ite_eq_right u,ite_eq_left v,ite_eq_left (g x v)]
        omega
      · simp only [ite_eq_right u,ite_eq_right v]
        omega

def Stock (R : Cube Q) (L : List Q) := ∀ {x y z q}, R x y z q → q ∈ L
def Layer (R : Cube Q) (r : Bool) (q : Q) := ∃ x y, R x y r q
def Both (R : Cube Q) (r : Bool) (q : Q) := ∃ x y : Bool, R x y r q
def Line (R : Cube Q) (r y : Bool) (q : Q) := ∃ x : Bool, R x y r q

theorem rev_stock (S : Stock R L) : Stock (rev R) L := fun a => S a

theorem rotate {r : Bool} {n : Nat} (h : n ≤ size L (Layer (rev R) r)) :
    n ≤ size L (Layer R r) := by
  have e : Layer (rev R) r = Layer R r := by
    funext q
    exact propext ⟨fun ⟨a,b,u⟩ => ⟨b,a,u⟩,fun ⟨a,b,u⟩ => ⟨b,a,u⟩⟩
  exact e ▸ h

theorem corner (H : Local R) (S : Stock R L) (r x y : Bool) :
    1 ≤ size L (R x y r) := by
  obtain ⟨_,u,_⟩ := H.cx x y r
  exact one (S u) u

theorem split_corner (H : Local R) (S : Stock R L) {r x : Bool} (y : Bool)
    (f : ¬ Lower R r x) : 2 ≤ size L (R x y r) := by
  obtain ⟨p,u,v⟩ := H.cx x y r
  obtain ⟨q,a,b⟩ := H.cz x y r
  have h : p ≠ q := by
    rintro rfl
    obtain ⟨t,g⟩ := H.wy p
    exact f ⟨t,g _ _ _ u,g _ _ _ v,g _ _ _ b⟩
  exact two (S u) (S a) h u a

theorem y_split (H : Local R) (S : Stock R L) {r y : Bool} (x : Bool)
    (f : ¬ Lower (rev R) r y) : 2 ≤ size L (R x y r) :=
  split_corner (flip H) (rev_stock S) x f

theorem line_add (H : Local R) {r x y : Bool} {a b}
    (u : a ≤ size L (R x y r)) (v : b ≤ size L (R (!x) y r)) :
    a+b ≤ size L (Line R r y) := by
  refine plus u v (fun _ k => ⟨x,k⟩) (fun _ k => ⟨!x,k⟩) ?_
  intro q i j
  have := H.ux i j
  cases x <;> contradiction

theorem line_total (H : Local R) {r y : Bool} {a b}
    (u : a ≤ size L (Line R r y)) (v : b ≤ size L (Line R r (!y))) :
    a+b ≤ size L (Both R r) := by
  apply plus u v
  · rintro q ⟨x,i⟩; exact ⟨x,y,i⟩
  · rintro q ⟨x,i⟩; exact ⟨x,!y,i⟩
  · rintro q ⟨x,i⟩ ⟨z,j⟩
    have := H.uy i j
    cases y <;> contradiction

theorem layer_floor {r : Bool} {a} (h : a ≤ size L (Both R r)) :
    a ≤ size L (Layer R r) := by
  apply Nat.le_trans h
  apply List.countP_mono_left
  intro q _
  simp only [decide_eq_true_eq]
  rintro ⟨x,y,g⟩
  exact ⟨x,y,g⟩

theorem four (H : Local R) (S : Stock R L) (r : Bool) : 4 ≤ size L (Layer R r) := by
  exact layer_floor (line_total H (line_add H (corner H S r false false) (corner H S r true false))
    (line_add H (corner H S r false true) (corner H S r true true)))

theorem absent_sign (H : Local R) {r : Bool} (A : Thin R r) (B : Thin (rev R) r) :
    ∃ s, ¬ Thick R r s ∧ ¬ Thick (rev R) r s := by
  have h := @thick_match _ _ H r
  unfold Thin at A B
  by_cases a : Thick R r false
  · exact ⟨true,fun b => Bool.false_ne_true (A _ _ a b),
      fun b => Bool.false_ne_true (h A B a b)⟩
  by_cases b : Thick (rev R) r false
  · exact ⟨true,fun c => Bool.false_ne_true (h A B c b).symm,
      fun c => Bool.false_ne_true (B _ _ b c)⟩
  exact ⟨false,a,b⟩

def SpareX (R : Cube Q) (r s : Bool) (q : Q) :=
  R s none r q ∧ R none none r q ∧ R s none none q

theorem spare_line (H : Local R) {r s : Bool} {q} (v : SpareX R r s q)
    (f : ¬ Thick (rev R) r s) {x z} (h : R x s z q) : False :=
  f (thick_lift (flip H) v.2.2 v.2.1 h)

theorem spare_star (H : Local R) {r s t : Bool} {q} (v : SpareX R r s q)
    (f : ¬ Thick (rev R) r s) (h : R none t r q) : False := by
  have := H.pair v.2.1 v.1 h
  subst t
  exact spare_line H v f h

theorem opposite_missing (H : Local R) {r s : Bool}
    (f : ¬ Thick (rev R) r s) (g : ¬ Thick R r s)
    (u : Lower R r s) : ¬ Lower (rev R) r s := by
  rintro ⟨q,a,b,c⟩
  obtain ⟨p,x,y,z⟩ := u
  have v : SpareX R r s p := ⟨x,y,z⟩
  have w : SpareX (rev R) r s q := ⟨a,b,c⟩
  have l : ¬Paired R r p := by
    rintro ⟨_,_,t⟩; exact spare_star H v f t
  have m : ¬Paired R r q := by
    rintro ⟨_,t,_⟩; exact spare_star (flip H) w g t
  have := spare H y b l m
  subst q
  exact spare_star H v f a

def TwoX (R : Cube Q) (r s : Bool) (q : Q) :=
  (∃ x : Bool, R x (!s) r q) ∧ R none (!s) r q

theorem seven_extra (H : Local R) (S : Stock R L) {r s : Bool}
    (f : ¬ Thick (rev R) r s) (g : ¬ Thick R r s)
    (u : Lower R r s) : 7 ≤ size L (Layer R r) := by
  have no := opposite_missing H f g u
  have fourA := line_add H (y_split H S false no) (y_split H S true no)
  obtain ⟨a,ha,hb⟩ := H.cx false (!s) r
  obtain ⟨b,hc,hd⟩ := H.cx true (!s) r
  have ne : a ≠ b := by rintro rfl; exact Bool.false_ne_true (H.ux ha hc)
  have twoA : 2 ≤ size L (TwoX R r s) :=
    two (S ha) (S hc) ne ⟨⟨false,ha⟩,hb⟩ ⟨⟨true,hc⟩,hd⟩
  have six : 6 ≤ size L (fun q => Line R r s q ∨ TwoX R r s q) := by
    refine plus fourA twoA (fun _ => Or.inl) (fun _ => Or.inr) ?_
    rintro q ⟨_,x⟩ ⟨_,y⟩
    have := H.uy x y
    cases s <;> contradiction
  obtain ⟨p,x,y,z⟩ := u
  have e : 1 ≤ size L (SpareX R r s) := one (S x) ⟨x,y,z⟩
  apply plus six e
  · rintro q (⟨a,i⟩|⟨_,i⟩)
    · exact ⟨a,s,i⟩
    · exact ⟨none,!s,i⟩
  · exact fun _ k => ⟨s,none,k.1⟩
  · rintro q (⟨a,i⟩|⟨_,i⟩) k
    · exact spare_line H k f i
    · exact spare_star H k f i

theorem seven (H : Local R) (S : Stock R L) {r : Bool}
    (A : Thin R r) (B : Thin (rev R) r) : 7 ≤ size L (Layer R r) := by
  obtain ⟨s,a,b⟩ := absent_sign H A B
  by_cases u : Lower R r s
  · exact seven_extra H S b a u
  by_cases v : Lower (rev R) r s
  · exact rotate (seven_extra (flip H) (rev_stock S) a b v)
  exact layer_floor (line_total H (line_add H (y_split H S false v) (y_split H S true v))
      (line_add H (split_corner H S (!s) u) (corner H S r (!s) (!s))))

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.one
#print axioms Spectrum.History.Counter.Fork.two
#print axioms Spectrum.History.Counter.Fork.plus
#print axioms Spectrum.History.Counter.Fork.rev_stock
#print axioms Spectrum.History.Counter.Fork.rotate
#print axioms Spectrum.History.Counter.Fork.corner
#print axioms Spectrum.History.Counter.Fork.split_corner
#print axioms Spectrum.History.Counter.Fork.y_split
#print axioms Spectrum.History.Counter.Fork.line_add
#print axioms Spectrum.History.Counter.Fork.line_total
#print axioms Spectrum.History.Counter.Fork.layer_floor
#print axioms Spectrum.History.Counter.Fork.four
#print axioms Spectrum.History.Counter.Fork.absent_sign
#print axioms Spectrum.History.Counter.Fork.spare_line
#print axioms Spectrum.History.Counter.Fork.spare_star
#print axioms Spectrum.History.Counter.Fork.opposite_missing
#print axioms Spectrum.History.Counter.Fork.seven_extra
#print axioms Spectrum.History.Counter.Fork.seven
