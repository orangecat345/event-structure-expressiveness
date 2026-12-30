import SlicePrice
namespace Spectrum.History.Counter
namespace Carry
/-- t is measured in units 2^(-q), l=102^q and p=104^q. -/
structure Estimate where
  t : Int
  l : Int
  p : Int

def start : Estimate := ⟨1,1,1⟩

def advance (m z : Int) (v : Estimate) : Estimate :=
  ⟨bill m z v.t v.l, 102*v.l, 104*v.p⟩

def times (m z : Int) (v : Estimate) : Nat → Estimate
  | 0 => v
  | n+1 => advance m z (times m z v n)

def ref (heavy bad near : Nat) : Estimate :=
  times 53 45 (times 57 36 (times 54 39 start heavy) bad) near

def ok (v : Estimate) : Bool :=
  decide (v.l ≤ v.t ∧ v.t ≤ 2*v.l ∧ v.p < v.t)

def test (heavy bad near : Nat) : Bool :=
  let q := heavy+bad+near
  let g := heavy+near
  if q = 0 ∨ g > 10 ∨ q > 16 ∨ (q = 15 ∧ g > 9) ∨ (q = 16 ∧ g > 4) then true
  else ok (ref heavy bad near)

/- Every nonempty prefix is again in this range. -/
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12000 in
theorem cells : (List.range 11).all (fun h =>
    (List.range 17).all (fun b => (List.range 11).all (fun a => test h b a))) = true := by
  decide +kernel

theorem all_rows {h b a : Nat} (pos : h+b+a > 0) (g : h+a ≤ 10)
    (q : h+b+a ≤ 16) (next : h+b+a = 15 → h+a ≤ 9)
    (last : h+b+a = 16 → h+a ≤ 4) :
    (ref h b a).l ≤ (ref h b a).t ∧ (ref h b a).t ≤ 2*(ref h b a).l ∧
    (ref h b a).p < (ref h b a).t := by
  have p := cells
  simp only [List.all_eq_true, List.mem_range] at p
  have r := p h (by omega) b (by omega) a (by omega)
  unfold test at r
  dsimp only at r
  rw [ite_eq_right (by omega)] at r
  exact of_decide_eq_true r

/-- Older certificate alone permits the common lower envelope (53,40). -/
theorem old : ∀ i : Fin 7, ok (times 53 40 start (i.val+1)) = true := by
  decide +kernel

theorem first_uncovered : (ref 11 0 0).t < (ref 11 0 0).p ∧
    (ref 10 0 0).p < (ref 10 0 0).t ∧ (ref 10 1 0).p < (ref 10 1 0).t := by
  decide +kernel

theorem bits : (2:Int)^39 < 52^7 ∧ (52:Int)^7 ≤ 2^40 ∧
    (52:Int)^6*57 > 2^40 ∧ (52:Int)^6*57 ≤ 2^41 := by
  decide +kernel
end Carry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Carry.cells
#print axioms Spectrum.History.Counter.Carry.all_rows
#print axioms Spectrum.History.Counter.Carry.old
#print axioms Spectrum.History.Counter.Carry.first_uncovered
#print axioms Spectrum.History.Counter.Carry.bits
