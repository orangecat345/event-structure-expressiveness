import ForkCharge
namespace Spectrum.History.Counter

namespace Fork
variable {Q : Type} {R : Cube Q} {L : List Q}
open scoped Classical

def Refusal (R : Cube Q) (r : Bool) (q : Q) :=
  ∃ y : Bool, R none y r q ∧ R none y none q

def Bridge (R : Cube Q) (r : Bool) (q : Q) := R none none r q ∧ R none none none q

theorem no_lower {r x : Bool} (f : Void R r) : ¬Lower R r x := by
  intro u
  exact f ⟨x, Or.inr ⟨fun ⟨y,h⟩ => f ⟨y,Or.inl h⟩,u⟩⟩

theorem no_literal (H : Local R) {r x : Bool} {q y z w} (f : Void R r)
    (a : R none y r q) (b : R none y none q) (c : R x z w q) : False :=
  f ⟨x,Or.inl (thick_lift H b a c)⟩

theorem refusal (H : Local R) (S : Stock R L) (r : Bool) :
    2 ≤ size L (Refusal R r) := by
  obtain ⟨p,a,b⟩ := H.cz none false r
  obtain ⟨q,c,d⟩ := H.cz none true r
  have ne : p ≠ q := by rintro rfl; exact Bool.false_ne_true (H.uy a c)
  exact two (S a) (S c) ne ⟨false,a,b⟩ ⟨true,c,d⟩

theorem ten_core (H : Local R) (S : Stock R L) {r} (f : Void R r) :
    10 ≤ size L (fun q => Both R r q ∨ Refusal R r q) := by
  have row : ∀ y, 4 ≤ size L (Line R r y) := fun y => line_add (x := false) H
    (split_corner H S y (no_lower f)) (split_corner H S y (no_lower f))
  refine plus (line_total H (row false) (row true)) (refusal H S r)
    (fun _ => Or.inl) (fun _ => Or.inr) ?_
  rintro q ⟨x,y,c⟩ ⟨_,a,b⟩
  exact no_literal H f a b c

theorem ten (H : Local R) (S : Stock R L) {r} (f : Void R r) :
    10 ≤ size L (Layer R r) := by
  apply Nat.le_trans (ten_core H S f)
  apply List.countP_mono_left
  intro q _
  simp only [decide_eq_true_eq]
  rintro (⟨x,y,c⟩|⟨y,a,_⟩)
  · exact ⟨x,y,c⟩
  · exact ⟨none,y,a⟩

theorem thirteen (H : Local R) (S : Stock R L) {r} (f : Void R r)
    (g : Void (rev R) r) : 13 ≤ size L (Layer R r) := by
  obtain ⟨q,a,b⟩ := H.cz none none r
  have h : 1 ≤ size L (Bridge R r) := one (S a) ⟨a,b⟩
  have e : 3 ≤ size L (fun p => Refusal (rev R) r p ∨ Bridge R r p) := by
    refine plus (refusal (flip H) (rev_stock S) r) h (fun _ => Or.inl) (fun _ => Or.inr) ?_
    rintro p ⟨_,u,_⟩ ⟨v,w⟩
    exact no_literal H f v w u
  apply plus (ten_core H S f) e
  · rintro p (⟨x,y,c⟩|⟨y,u,_⟩)
    · exact ⟨x,y,c⟩
    · exact ⟨none,y,u⟩
  · rintro p (⟨x,u,_⟩|⟨u,_⟩)
    · exact ⟨x,none,u⟩
    · exact ⟨none,none,u⟩
  · rintro p (⟨x,y,c⟩|⟨y,c,_⟩) (⟨_,u,v⟩|⟨u,v⟩)
    all_goals exact no_literal (flip H) g u v c

theorem charge (H : Local R) (S : Stock R L) {r : Bool}
    (A : Thin R r) (B : Thin (rev R) r) :
    11+(if Void R r then 3 else 0)+(if Void (rev R) r then 3 else 0) ≤ L.length := by
  have c : 7+(if Void R r then 3 else 0)+(if Void (rev R) r then 3 else 0) ≤ size L (Layer R r) := by
    split <;> split
    · exact thirteen H S (by assumption) (by assumption)
    · exact ten H S (by assumption)
    · exact rotate (ten (flip H) (rev_stock S) (by assumption))
    · exact seven H S A B
  have e : 7+(if Void R r then 3 else 0)+(if Void (rev R) r then 3 else 0)+4 ≤
      size L (fun _ => True) := by
    refine plus c (four H S (!r)) (fun _ _ => trivial) (fun _ _ => trivial) ?_
    rintro q ⟨_,_,u⟩ ⟨_,_,v⟩
    have := H.uz u v
    cases r <;> contradiction
  have p : size L (fun _ => True) ≤ L.length := List.countP_le_length
  omega

def Double (R : Cube Q) (r : Bool) := Thick R r false ∧ Thick R r true

theorem narrow (R : Cube Q) (r : Bool) : Thin R r ↔ ¬Double R r := by
  constructor
  · exact fun f ⟨a,b⟩ => Bool.false_ne_true (f _ _ a b)
  · intro h a b u v
    cases a <;> cases b <;> first | rfl | exact False.elim (h ⟨u,v⟩) | exact False.elim (h ⟨v,u⟩)

theorem no_crossing (H : Local R) {r t : Bool} (A : Double R r)
    (B : Double (rev R) t) : r=t := by
  obtain ⟨a,_,u,v,w⟩ := A.1
  obtain ⟨b,_,i,j,k⟩ := A.2
  obtain ⟨c,_,l,m,n⟩ := B.1
  obtain ⟨d,_,o,p,q⟩ := B.2
  have ab : a ≠ b := by rintro rfl; exact Bool.false_ne_true (H.ux w k)
  have cd : c ≠ d := by rintro rfl; exact Bool.false_ne_true (H.uy n q)
  rcases H.cap u i l o with f|f|f|f|f|f
  · exact False.elim (ab f)
  · subst c; exact H.uz v m
  · subst d; exact H.uz v p
  · subst c; exact H.uz j m
  · subst d; exact H.uz j p
  · exact False.elim (cd f)

theorem double_cover (H : Local R) {r : Bool} (A : Double R r) (t : Bool) :
    ∃ b, Thick (rev R) b t := by
  obtain ⟨a,_,u,v,w⟩ := A.1
  obtain ⟨b,_,i,j,k⟩ := A.2
  obtain ⟨c,l,m⟩ := H.cz none none (!r)
  obtain ⟨d,p,q⟩ := H.cy none t none
  have ab : a ≠ b := by rintro rfl; exact Bool.false_ne_true (H.ux w k)
  have ac : a ≠ c := by rintro rfl; have := H.uz v l; cases r <;> contradiction
  have bc : b ≠ c := by rintro rfl; have := H.uz j l; cases r <;> contradiction
  rcases H.cap u i m q with f|f|f|f|f|f
  · exact False.elim (ab f)
  · exact False.elim (ac f)
  · subst d; exact ⟨r,a,none,u,v,p⟩
  · exact False.elim (bc f)
  · subst d; exact ⟨r,b,none,i,j,p⟩
  · subst d; exact ⟨!r,c,none,m,l,p⟩

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.no_lower
#print axioms Spectrum.History.Counter.Fork.no_literal
#print axioms Spectrum.History.Counter.Fork.refusal
#print axioms Spectrum.History.Counter.Fork.ten_core
#print axioms Spectrum.History.Counter.Fork.ten
#print axioms Spectrum.History.Counter.Fork.thirteen
#print axioms Spectrum.History.Counter.Fork.charge
#print axioms Spectrum.History.Counter.Fork.narrow
#print axioms Spectrum.History.Counter.Fork.no_crossing
#print axioms Spectrum.History.Counter.Fork.double_cover
