import Std
namespace Spectrum.History.Counter
namespace Carry

/-- A representative of a column remains a representative at every row.
    Only the common return path in the complementary coordinates is needed. -/
theorem distinct {X Y C : Type} (f : X → Y → C)
    (back : ∀ x x' y y', f x y = f x y' → f x' y = f x' y')
    {x y z} (ne : f x y ≠ f x z) (x' : X) : f x' y ≠ f x' z :=
  fun eq => ne (back x' x y z eq)

/-- A local equivalence class with no diagonal in the chosen chart
    contributes a whole disjoint copy of the other columns. -/
theorem separate {X Y C : Type} (f : X → Y → C)
    (isolated : X → Prop) (inChart : X → Prop)
    (fixed : ∀ x x' y y', isolated x → inChart x' → f x y = f x' y' → x = x')
    {x x' y y'} (a : isolated x) (b : inChart x') (c : x ≠ x') :
    f x y ≠ f x' y' :=
  fun eq => c (fixed x x' y y' a b eq)

theorem tagged {z a b r : Int}
    (cover : z+a+b=48+r) (labels : 3*z+2*a+b=144)
    (small : z+a < 52) : 45-r ≤ z := by omega

theorem endpoints {n e : Int} (m : n=46+7) (v : e<9) :
    45 ≤ n-e := by omega

/-- Columns selected at a single row stay distinct during a transport.
    Multiply prices by 2 at each step. -/
theorem repeated {cap : Nat → Int} (T : ∀ j, 102*cap j ≤ 2*cap (j+1))
    (n : Nat) : 102^n*cap 0 ≤ 2^n*cap n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Int.mul_le_mul_of_nonneg_left (T n) (show (0:Int) ≤ 2^n from Int.pow_nonneg (by decide))
    have k := Int.mul_le_mul_of_nonneg_left ih (show (0:Int) ≤ 102 by decide)
    rw [Int.pow_succ, Int.pow_succ]
    grind

def bill (m z t l : Int) := 2*(z*(t-l)+m*l)

/-- One unrestricted term with the full price t and one residual term
    transported at price l. The residual need not be a submachine. -/
theorem split {m z t l fixedPart rest total : Int}
    (a : z*t ≤ fixedPart) (b : (m-z)*l ≤ rest)
    (c : fixedPart+rest ≤ total) : bill m z t l ≤ 2*total := by
  unfold bill
  grind

theorem raise {m z t l t' : Int} (hz : 0 ≤ z) (ht : t ≤ t') :
    bill m z t l ≤ bill m z t' l := by
  have h := Int.mul_le_mul_of_nonneg_left ht hz
  unfold bill
  grind

theorem improve {m z z' t l : Int} (hz : z ≤ z') (ht : l ≤ t) :
    bill m z t l ≤ bill m z' t l := by
  have h := Int.mul_le_mul_of_nonneg_right hz (show 0 ≤ t-l by omega)
  unfold bill
  omega

/-- Covers every r, even if the numerical bound 45-r is loose. -/
theorem reduce {r s z t l : Int} (rs : s ≤ r) (hz : 45-r ≤ z)
    (ht : l ≤ t) (hi : t ≤ 2*l) :
    bill (48+s) (45-s) t l ≤ bill (48+r) z t l := by
  have a := Int.mul_nonneg (show 0 ≤ z+r-45 by omega) (show 0 ≤ t-l by omega)
  have b := Int.mul_nonneg (show 0 ≤ r-s by omega) (show 0 ≤ 2*l-t by omega)
  unfold bill
  grind

end Carry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Carry.distinct
#print axioms Spectrum.History.Counter.Carry.separate
#print axioms Spectrum.History.Counter.Carry.tagged
#print axioms Spectrum.History.Counter.Carry.endpoints
#print axioms Spectrum.History.Counter.Carry.repeated
#print axioms Spectrum.History.Counter.Carry.split
#print axioms Spectrum.History.Counter.Carry.raise
#print axioms Spectrum.History.Counter.Carry.improve
#print axioms Spectrum.History.Counter.Carry.reduce
