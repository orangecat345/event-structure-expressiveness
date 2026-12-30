import Std
namespace Spectrum.History.Counter

namespace RealFork

/-- A relabelling of each of d,a,b,c. A pivot also has a type bit.
    Here 'highA' records the surviving a-identity (not the A/B fork type). -/
structure Swap where
  d : Bool
  a : Bool
  b : Bool
  c : Bool
structure Pivot where
  typeA : Bool
  highD : Bool
  highA : Bool

def add (u v : Swap) : Swap := ⟨u.d ^^ v.d,u.a ^^ v.a,u.b ^^ v.b,u.c ^^ v.c⟩
def rename (g : Swap) (x : Pivot) : Pivot :=
  ⟨x.typeA,x.highD ^^ g.d,x.highA ^^ g.a⟩
def pole (v : Bool) (x : Pivot) := if v then !x.highA else x.typeA
def char (v : Bool) (g : Swap) := v && g.a
def table (p q b : Bool) (x y : Pivot) := (pole p x ^^ pole q y) ^^ b

theorem change (p : Bool) (g : Swap) (x : Pivot) :
    (pole p (rename g x) ^^ pole p x) = char p g := by
  cases p <;> simp [rename,pole,char]
  cases x.highA <;> cases g.a <;> rfl

theorem hom (p : Bool) (g h : Swap) :
    char p (add g h) = (char p g ^^ char p h) := by
  cases p <;> simp [char,add]

theorem xor_change (x y k l : Bool) :
    ((((x ^^ k) ^^ l) ^^ ((y ^^ k) ^^ l))) = (x ^^ y) := by
  revert x y k l
  decide

theorem left_difference (p q b : Bool) (g : Swap) (x y : Pivot) :
    (table p q b (rename g x) y ^^ table p q b x y) = char p g := by
  unfold table
  rw [xor_change,change]

theorem right_difference (p q b : Bool) (g : Swap) (x y : Pivot) :
    (table p q b x (rename g y) ^^ table p q b x y) = char q g := by
  unfold table
  rw [Bool.xor_comm (pole p x),Bool.xor_comm (pole p x),xor_change,change]

theorem flat (p q b : Bool) (x u y v : Pivot) :
    ((table p q b x y ^^ table p q b u y) ^^ (table p q b x v ^^ table p q b u v)) = false := by
  unfold table
  rw [xor_change,xor_change,Bool.xor_self]

def toggle : Swap := ⟨false,true,false,false⟩

theorem read_character (p : Bool) : char p toggle = p := by
  cases p <;> rfl

theorem recognition (p q b u v d : Bool) (x y : Pivot)
    (h : ∀ a c, table p q b a c = table u v d a c) : p = u ∧ q = v ∧ b = d := by
  have l := left_difference p q b toggle x y
  have r := right_difference p q b toggle x y
  rw [h,h,left_difference,read_character,read_character] at l
  rw [h,h,right_difference,read_character,read_character] at r
  subst p q
  refine ⟨rfl,rfl,?_⟩
  have e := h x y
  unfold table at e
  exact Bool.xor_right_inj.mp e

def widthPrice (p q : Bool) (h k : Nat) :=
  let n := fun a : Bool => if a then 62 else 50
  let excess := if p && q then 40 else if p || q then 120 else 78
  (n p + h) * (n q + k) + excess

theorem layer (p q : Bool) (h k : Nat) :
    widthPrice p q h k = widthPrice p q 0 0 + h*(if q then 62 else 50) +
       k*(if p then 62 else 50) + h*k := by
  cases p <;> cases q <;>
    simp [widthPrice,Nat.add_mul,Nat.mul_add,Nat.mul_comm 50 k,Nat.mul_comm 62 k] <;> omega

theorem extra_price (p q : Bool) :
    widthPrice p q 0 0 =
      2578 + 642 * (p.toNat+q.toNat) + 22 * (p.toNat*q.toNat) := by
  cases p <;> cases q <;> rfl

theorem binary_threshold (p q : Bool) (i j : Fin 4) :
    let price := widthPrice p q (2*i.val) (2*j.val)
    2048 < price ∧ price ≤ 8192 ∧
    (4096 < price ↔ p = true ∧ q = true ∧ 2 ≤ i.val + j.val) := by
  revert p q i j
  decide

end RealFork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.RealFork.change
#print axioms Spectrum.History.Counter.RealFork.hom
#print axioms Spectrum.History.Counter.RealFork.xor_change
#print axioms Spectrum.History.Counter.RealFork.left_difference
#print axioms Spectrum.History.Counter.RealFork.right_difference
#print axioms Spectrum.History.Counter.RealFork.flat
#print axioms Spectrum.History.Counter.RealFork.read_character
#print axioms Spectrum.History.Counter.RealFork.recognition
#print axioms Spectrum.History.Counter.RealFork.layer
#print axioms Spectrum.History.Counter.RealFork.extra_price
#print axioms Spectrum.History.Counter.RealFork.binary_threshold
