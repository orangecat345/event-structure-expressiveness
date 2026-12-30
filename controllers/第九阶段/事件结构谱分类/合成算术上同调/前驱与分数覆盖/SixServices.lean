import Std
namespace Spectrum.History.Counter
namespace LayerPrice

/-- Six requests. Close the second path only in the second instance. -/
structure Use where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def cleanPair (x y : Bool) := ¬(x = true ∧ y = true)

def fits (s : Use) (close : Bool) :=
  cleanPair s.a s.b ∧ cleanPair s.b s.c ∧ cleanPair s.a s.c ∧
  cleanPair s.d s.e ∧ cleanPair s.e s.f ∧ (close = true → cleanPair s.d s.f)

def count (s : Use) :=
  s.a.toNat + s.b.toNat + s.c.toNat + s.d.toNat + s.e.toNat + s.f.toNat

theorem pathThree (x y z : Bool) (p : cleanPair x y) (q : cleanPair y z) :
    x.toNat + y.toNat + z.toNat ≤ 2 := by
  cases x <;> cases y <;> cases z <;> simp_all [cleanPair]

theorem cycleOne (x y z : Bool) (p : cleanPair x y) (q : cleanPair y z) (r : cleanPair x z) :
    x.toNat + y.toNat + z.toNat ≤ 1 := by
  cases x <;> cases y <;> cases z <;> simp_all [cleanPair]

theorem spare (s : Use) (close : Bool) (leg : fits s close) :
    count s ≤ if close then 2 else 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := leg
  have left := cycleOne _ _ _ a b c
  unfold count
  cases close with
  | true =>
    have right := cycleOne _ _ _ d e (f rfl)
    simp only [ite_true]
    omega
  | false =>
    have right := pathThree _ _ _ d e
    simp only [Bool.false_eq_true,ite_false]
    omega

def takeSet (close : Bool) : Use := ⟨true,false,false,true,false,!close⟩

theorem attained (flag : Bool) :
    fits (takeSet flag) flag ∧ count (takeSet flag) = (if flag then 2 else 3) := by
  cases flag <;> simp [takeSet,fits,cleanPair,count]

def costOne (h : Nat) (s : Use) := h + 6 + (6 - count s)

theorem loopPrice (s : Use) (flag : Bool) (leg : fits s flag) :
    (if flag then 17 else 16) = costOne 7 (takeSet flag) ∧
    costOne 7 (takeSet flag) ≤ costOne 7 s := by
  have b := spare s flag leg
  have a := (attained flag).2
  unfold costOne
  cases flag <;> simp at a b ⊢ <;> omega

theorem primePrice (s : Use) (flag : Bool) (leg : fits s flag) :
    (if flag then 33 else 32) = costOne 23 (takeSet flag) ∧
    costOne 23 (takeSet flag) ≤ costOne 23 s := by
  have b := spare s flag leg
  have a := (attained flag).2
  unfold costOne
  cases flag <;> simp at a b ⊢ <;> omega

end LayerPrice
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LayerPrice.pathThree
#print axioms Spectrum.History.Counter.LayerPrice.cycleOne
#print axioms Spectrum.History.Counter.LayerPrice.spare
#print axioms Spectrum.History.Counter.LayerPrice.attained
#print axioms Spectrum.History.Counter.LayerPrice.loopPrice
#print axioms Spectrum.History.Counter.LayerPrice.primePrice
