import Std
namespace Spectrum.History.Counter

namespace TwoPrices
variable {Q : Type}

def forbidden (S : Bool → Bool → Q → Prop) : Prop :=
  ∀ s x y, S false false s → S true y s → S x true s → False

theorem corner_conflict {S : Bool → Bool → Q → Prop} (no : forbidden S)
    {x y : Bool} {s : Q} (col : ∀ u, S x u s) (row : ∀ u, S u y s) :
    x = true ∧ y = true := by
  cases x <;> cases y
  · exact False.elim (no s false false (col false) (row true) (col true))
  · exact False.elim (no s false true (col false) (row true) (col true))
  · exact False.elim (no s true false (row false) (row true) (col true))
  · exact ⟨rfl,rfl⟩

theorem cross_route {S : Bool → Bool → Q → Prop}
    (no : forbidden S) (other : forbidden (fun x y => S (!x) y))
    {x y : Bool} {s : Q} (col : ∀ u, S x u s) (row : ∀ u, S u y s) : False := by
  obtain ⟨rfl,_⟩ := corner_conflict no col row
  have t := corner_conflict (x := false) (y := y) (s := s) other col (fun u => row (!u))
  exact Bool.false_ne_true t.1

theorem horizontal {S : Bool → Bool → Q → Prop} (no : forbidden S)
    {p q : Q} (a : ∀ u, S u false p) (b : ∀ u, S u true q) : p ≠ q := by
  rintro rfl
  exact no p false false (a false) (a true) (b false)

theorem vertical {S : Bool → Bool → Q → Prop} (no : forbidden S)
    {p q : Q} (a : ∀ u, S false u p) (b : ∀ u, S true u q) : p ≠ q := by
  rintro rfl
  exact no p false false (a false) (b false) (a true)

theorem overlay_floor {p q r : Nat}
    (lp : 52 ≤ p) (lq : 52 ≤ q) (base : 50 ≤ r)
    (zero : r = 50 → 53 ≤ p ∧ 53 ≤ q)
    (same : p = 52 → q = 52 → 52 ≤ r) :
    50+(if p=52 then 1 else 0)+(if q=52 then 1 else 0) ≤ r := by
  split <;> split <;> omega

theorem restricted {p q a b : Nat}
    (P : p ≥ 52) (Q' : q ≥ 52) (A : a ≥ 2) (B : b ≥ 2)
    (avoid : 53 ≤ p ∨ 53 ≤ q) :
    270 ≤ 3*p+2*q+3*a+b := by omega

theorem restricted_short {p q a b : Nat}
    (P : p ≥ 52) (Q' : q ≥ 52) (A : a ≥ 2) (B : b ≥ 2)
    (avoid : p ≠ 52 ∨ q ≠ 52 ∨ a ≠ 2 ∨ b ≠ 2) :
    269 ≤ 3*p+2*q+3*a+b := by omega

theorem two_lower {n : Nat}
    (cases : 52*50 ≤ n ∨ 45*51+6*50 ≤ n ∨ 40*51+2*270 ≤ n ∨
        40*50+21+10*52+8*5 ≤ n ∨
        2000+400+100+4*4+4*9+2*13 ≤ n) :
    2578 ≤ n ∧ (n=2578 → n < 40*51+2*270 ∧ n < 40*50+21+10*52+8*5) := by omega

theorem two_count : 2450+30+30+32+36=(2578 : Nat) ∧ 2578+22=50*52 := by decide

theorem three_extra {a b x y : Nat}
    (small : (52 ≤ a ∧ 52 ≤ b ∧ 64 ≤ x ∧ 64 ≤ y) ∨
             (52 ≤ a ∧ 204 ≤ x ∧ 64 ≤ y) ∨
             (52 ≤ b ∧ 64 ≤ x ∧ 204 ≤ y)) :
    500 ≤ 3*a+2*b+3*x+y := by omega

theorem three_broad {a b x y : Nat}
    (large : (52 ≤ a ∧ 52 ≤ b ∧ 52 ≤ x ∧ 52 ≤ y) ∨
             (52 ≤ a ∧ 103 ≤ x ∧ 52 ≤ y) ∨
             (52 ≤ b ∧ 52 ≤ x ∧ 103 ≤ y)) :
    363 ≤ 3*a+2*b+3*x+y := by omega

theorem three_cases {n : Nat}
    (cases : 53*2500 ≤ n ∨ 40*2578+12*2500 ≤ n ∨
        45*2595+6*2500 ≤ n ∨ 40*2578+10*2704+8*260 ≤ n ∨
        40*2595+10*2704+2*500 ≤ n ∨
        19*2595+21*(12*51+40*50)+10*2704+2*363 ≤ n) :
    131775 ≤ n ∧ 2^17+703 ≤ n := by omega

theorem add_reports (a b : Nat) :
    2578+50*(a+b)+a*b=(50+a)*(50+b)+78 := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm a 50]
  omega

theorem bounds : 2516*52 ≤ 2^17 ∧ 2^17 < (131775 : Nat) ∧
    2578*52 = (134056 : Nat) ∧ 134056 ≤ 2^18 := by decide
end TwoPrices
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.TwoPrices.corner_conflict
#print axioms Spectrum.History.Counter.TwoPrices.cross_route
#print axioms Spectrum.History.Counter.TwoPrices.horizontal
#print axioms Spectrum.History.Counter.TwoPrices.vertical
#print axioms Spectrum.History.Counter.TwoPrices.overlay_floor
#print axioms Spectrum.History.Counter.TwoPrices.restricted
#print axioms Spectrum.History.Counter.TwoPrices.restricted_short
#print axioms Spectrum.History.Counter.TwoPrices.two_lower
#print axioms Spectrum.History.Counter.TwoPrices.two_count
#print axioms Spectrum.History.Counter.TwoPrices.three_extra
#print axioms Spectrum.History.Counter.TwoPrices.three_broad
#print axioms Spectrum.History.Counter.TwoPrices.three_cases
#print axioms Spectrum.History.Counter.TwoPrices.add_reports
#print axioms Spectrum.History.Counter.TwoPrices.bounds
