import Std
namespace Spectrum.History.Counter

namespace Symmetry

variable {Q X Y G A : Type}
/-- Candidacy of a common code. A permutation fixing x fixes its code
    after erasure. Thus it must move y only to a compatible point. -/
theorem fixing_one (input : X → X) (rename : Q → Q) (enc : X → Y → Q)
    (equiv : ∀ x y, enc (input x) y = rename (enc x y))
    {x z : X} {u v : Y} (same : enc x u = enc z v)
    (fx : input x = x) : enc (input z) v = enc z v := by
  rw [equiv, ← same, ← equiv, fx]

/-- Reachability transport of the quotient relation under a D-letter.
    An input touching only D commutes with all stabilizers of X. -/
theorem orbit_step (shift : G → Q → Q) (step : Q → Q)
    (comm : ∀ g q, step (shift g q) = shift g (step q))
    (valid : G → Prop) {q r : Q} (orbit : ∃ g, valid g ∧ shift g q = r) :
    ∃ g, valid g ∧ shift g (step q) = step r := by
  obtain ⟨g,h,rfl⟩ := orbit
  exact ⟨g,h,(comm g q).symm⟩

theorem same_orbit_view (shift : G → Q → Q) (out : Q → A)
    (preserve : ∀ g q, out (shift g q) = out q)
    {q r : Q} (orbit : ∃ g, shift g q = r) :
    out q = out r := by
  obtain ⟨g,rfl⟩ := orbit
  exact (preserve _ _).symm

/-- The canonical-prefix candidate filter is natural with respect
    to reindexing. It uses exactly the new letter and the old filter. -/
def keep (before : G → Prop) (letter : G → Nat) (g : G) : Prop :=
  before g ∧ ∀ h, before h → letter g ≤ letter h

theorem keep_renaming (before : G → Prop) (letter : G → Nat)
    (shift back : G → G) (left : ∀ g, back (shift g) = g)
    (g : G) :
    keep (fun x => before (back x)) (fun x => letter (back x)) (shift g) ↔
    keep before letter g := by
  unfold keep
  simp only [left]
  constructor
  · rintro ⟨h,u⟩
    exact ⟨h,fun r v => by simpa [left] using u (shift r) (by simpa [left])⟩
  · rintro ⟨h,u⟩
    exact ⟨h,fun r v => u _ v⟩

/-- Bounds on weighted sums of columns. The offset is an arbitrary chart
    contribution. A zero global sum is enough, even for nonuniform budgets. -/
def total (xs : List A) (w : A → Int) : Int := (xs.map w).sum
theorem column_fee (xs : List A) (mass before after shared cap : A → Int)
    (ok : ∀ a ∈ xs, mass a + after a - before a + shared a ≤ cap a) :
    total xs mass + total xs after - total xs before + total xs shared ≤ total xs cap := by
  induction xs with
  | nil => simp [total]
  | cons x tail ih =>
    have p := ok x (by simp)
    have t := ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem chart_lower (xs : List A) (mass before after shared cap : A → Int)
    (ok : ∀ a ∈ xs, mass a + after a - before a + shared a ≤ cap a)
    (move : total xs before ≤ total xs after)
    (pair : total xs shared = 0) : total xs mass ≤ total xs cap := by
  have z := column_fee xs mass before after shared cap ok
  omega

theorem rotation_multiplier (r b : Int) (h : 5968*r ≤ (2*25+6*13)*b) :
    373*r ≤ 8*b := by omega

theorem full_multiplier (r b : Int) (h : 2256*r ≤ (2*0+6*8)*b) :
    47*r ≤ b := by omega

theorem orbit_multiplier (r b : Int) (h : 88*r ≤ 2*b) : 44*r ≤ b := by omega

end Symmetry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Symmetry.fixing_one
#print axioms Spectrum.History.Counter.Symmetry.orbit_step
#print axioms Spectrum.History.Counter.Symmetry.same_orbit_view
#print axioms Spectrum.History.Counter.Symmetry.keep_renaming
#print axioms Spectrum.History.Counter.Symmetry.column_fee
#print axioms Spectrum.History.Counter.Symmetry.chart_lower
#print axioms Spectrum.History.Counter.Symmetry.rotation_multiplier
#print axioms Spectrum.History.Counter.Symmetry.full_multiplier
#print axioms Spectrum.History.Counter.Symmetry.orbit_multiplier
