import Std
namespace Spectrum.History.Counter

namespace Polarity

def rephase (sign a b : Bool) := (sign ^^ a) ^^ b
def pin (x y : Bool) := x ^^ y

theorem forced {source old sign : Bool} (flip : (source ^^ sign) ≠ old) :
    sign = (source ^^ (!old)) := by
  cases source <;> cases old <;> cases sign <;> simp_all

theorem update (u v w x y : Bool) :
    ((u ^^ x) ^^ rephase w x y) = (v ^^ y) ↔ (u ^^ w) = v := by
  cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> decide

/-- A walk records (edge sign, phase flip at its destination). -/
def total : List (Bool × Bool) → Bool
  | [] => false
  | (d,_)::p => d ^^ total p
def altered : Bool → List (Bool × Bool) → Bool
  | _, [] => false
  | x,(d,y)::p => rephase d x y ^^ altered y p
def finalBit : Bool → List (Bool × Bool) → Bool
  | x,[] => x
  | _,(_,y)::p => finalBit y p

theorem cancel (p : List (Bool × Bool)) (x) :
    altered x p = (total p ^^ x ^^ finalBit x p) := by
  induction p generalizing x with
  | nil => simp [total,altered,finalBit]
  | cons a p ih =>
    rcases a with ⟨d,y⟩
    simp only [total,altered,finalBit,ih]
    generalize total p = a
    generalize finalBit y p = b
    cases d <;> cases y <;> cases x <;> cases a <;> cases b <;> decide

theorem period (p : List (Bool × Bool)) (x) (cl : finalBit x p = x) :
    altered x p = total p := by
  rw [cancel,cl]
  cases total p <;> cases x <;> decide

theorem split_vertex {d h k x y : Bool} :
    rephase d (x ^^ h) (y ^^ k) = pin x (y ^^ rephase d h k) := by
  cases d <;> cases h <;> cases k <;> cases x <;> cases y <;> decide

/-- A finite-capacity hyperedge with two auxiliary nodes. Whenever it
has both sides, a finite cut must cross its priced middle arc. -/
def Split (t : List Bool) := false ∈ t ∧ true ∈ t
def Valid (t : List Bool) (a b : Bool) :=
  (false ∈ t → a = false) ∧ (true ∈ t → b = true)

theorem must_pay {t a b} (v : Valid t a b) (s : Split t) :
    a=false ∧ b=true := ⟨v.1 s.1,v.2 s.2⟩

theorem exact_gate (t) : ∃ a b, Valid t a b ∧ (a=false ∧ b=true ↔ Split t) := by
  refine ⟨!decide (false ∈ t),decide (true ∈ t),?_⟩
  simp [Valid,Split]

theorem pair_rule : ∀ x y : Bool,
    ∃ z : Bool, ∀ b : Bool,
      (z.toNat + (rephase true z x).toNat + (rephase true z y).toNat =
        1 - (x && y).toNat) ∧
      (1 - (x && y).toNat ≤ b.toNat + (rephase true b x).toNat +
        (rephase true b y).toNat) ∧
      ((x ≠ y) → (rephase true b x = true ∨ rephase true b y = true)) := by
  decide +kernel

end Polarity
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Polarity.forced
#print axioms Spectrum.History.Counter.Polarity.update
#print axioms Spectrum.History.Counter.Polarity.cancel
#print axioms Spectrum.History.Counter.Polarity.period
#print axioms Spectrum.History.Counter.Polarity.split_vertex
#print axioms Spectrum.History.Counter.Polarity.must_pay
#print axioms Spectrum.History.Counter.Polarity.exact_gate
#print axioms Spectrum.History.Counter.Polarity.pair_rule
