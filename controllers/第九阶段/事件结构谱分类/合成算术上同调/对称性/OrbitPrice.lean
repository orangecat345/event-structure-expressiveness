import Std
namespace Spectrum.History.Counter

namespace Symmetry
abbrev Cnt := Nat
abbrev Fee := Nat

/-- The triple (3,3,3) is the empty slot in a d-layer. -/
def fall (a b c e f g : Cnt) : Bool :=
  a == 3 || e == 3 || ((decide (a > e) && decide (b > f)) ||
    (decide (a > e) && decide (c > g)) || (decide (b > f) && decide (c > g)))

def hist (a b c z : Cnt) : Cnt :=
  (if a == z then 1 else 0) + (if b == z then 1 else 0) + (if c == z then 1 else 0)

/-- Half-integer weights, multiplied by 6/|stabilizer|. -/
def charge (d a b c : Cnt) : Fee :=
  let j := hist a b c 0
  let k := hist a b c 2
  if a == 3 then 0 else
  if j == 3 && k == 0 then (if d == 0 then 2 else if d == 1 then 2 else 0) else
  if j == 2 && k == 0 then (if d == 0 then 6 else if d == 1 then 3 else 0) else
  if j == 2 && k == 1 then (if d == 0 then 6 else if d == 1 then 3 else 0) else
  if j == 1 && k == 0 then (if d == 0 then 3 else if d == 1 then 6 else 6) else
  if j == 1 && k == 1 then (if d == 0 then 6 else if d == 1 then 6 else 6) else
  if j == 1 && k == 2 then (if d == 0 then 0 else if d == 1 then 0 else 6) else
  if j == 0 && k == 0 then (if d == 0 then 0 else if d == 1 then 2 else 2) else
  if j == 0 && k == 1 then (if d == 0 then 3 else if d == 1 then 6 else 6) else
  if j == 0 && k == 2 then (if d == 0 then 0 else if d == 1 then 0 else 6) else
  if j == 0 && k == 3 then (if d == 0 then 0 else if d == 1 then 0 else 2) else
  0

def cap (a b c e f g h i j : Cnt) : Fee :=
  let u := a == b && e == f && h == i
  let v := a == c && e == g && h == j
  let w := b == c && f == g && i == j
  if u && v then 2 else if u || v || w then 6 else 12


def checkRows (x y z : Fin 28) : Bool :=
  let value (u : Fin 28) (k : Nat) := if u.val == 27 then 3 else u.val / k % 3
  let a := value x 9
  let b := value x 3
  let c := value x 1
  let e := value y 9
  let f := value y 3
  let g := value y 1
  let h := value z 9
  let i := value z 3
  let j := value z 1
  if fall a b c e f g && fall a b c h i j && fall e f g h i j then
    decide (charge 0 a b c + charge 1 e f g + charge 2 h i j ≤ cap a b c e f g h i j)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem every_orbit_charge : ∀ x y z : Fin 28, checkRows x y z = true := by
  decide +kernel

set_option exponentiation.threshold 512 in
theorem symmetry_bit_gaps :
    (3*(43:Nat)^50+3^50 ≤ 2^273 ∧ 2^273 < 47*(44:Nat)^49) ∧
    (3*(50:Nat)^55+1 ≤ 2^312 ∧ 2^312 < 54*(51:Nat)^54) := by decide

end Symmetry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Symmetry.every_orbit_charge
#print axioms Spectrum.History.Counter.Symmetry.symmetry_bit_gaps
