import Std
namespace Spectrum.History.Counter

/- Integer degree-two cohomology of the boundary of a tetrahedron.
   Faces are 012,013,023,123. Edges are 01,02,03,12,13,23. -/
structure FaceForm where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

structure EdgeForm where
  i : Int
  j : Int
  k : Int
  l : Int
  m : Int
  n : Int

def cob (x : EdgeForm) : FaceForm :=
  ⟨x.l-x.j+x.i, x.m-x.k+x.i, x.n-x.k+x.j, x.n-x.m+x.l⟩

def period (z : FaceForm) : Int := z.d-z.c+z.b-z.a

def dif (z w : FaceForm) : FaceForm :=
  ⟨z.a-w.a, z.b-w.b, z.c-w.c, z.d-w.d⟩

theorem chain (x : EdgeForm) : period (cob x) = 0 := by
  unfold period cob
  dsimp
  omega

theorem exact₂ (z : FaceForm) : period z = 0 ↔ ∃ x, cob x = z := by
  constructor
  · intro h
    refine ⟨⟨0,0,0,z.a,z.b,z.c⟩, ?_⟩
    cases z
    simp [period] at h
    simp [cob]
    omega
  · rintro ⟨x,rfl⟩
    exact chain x

theorem same_class (z w : FaceForm) :
    (∃ x, cob x = dif z w) ↔ period z = period w := by
  rw [← exact₂]
  simp [period,dif]
  omega

theorem every_period (d : Int) : ∃ z, period z = d :=
  ⟨⟨0,0,0,d⟩, by simp [period]⟩

theorem period_sub (z w : FaceForm) :
    period (dif z w) = period z - period w := by
  simp [period,dif]
  omega

/- An extra 3-cell uses period as its coboundary. In degree one,
   (g01,g02,g03) give a primitive after fixing vertex 0 to zero. -/
theorem exact₁ (x : EdgeForm) :
    cob x = ⟨0,0,0,0⟩ ↔
    x.l = x.j-x.i ∧ x.m = x.k-x.i ∧ x.n = x.k-x.j := by
  simp [cob]
  omega

/- Propagation of a pattern identified by each adjacent restriction. -/
variable {Chart Code Pat : Type}
inductive LocalPath (rel : Chart → Chart → Prop) (a : Chart) : Chart → Prop where
  | refl : LocalPath rel a a
  | tail {b c} : LocalPath rel a b → rel b c → LocalPath rel a c

theorem glue_along (rel : Chart → Chart → Prop) (f : Chart → Pat)
    (common : Chart → Chart → Pat → Code)
    (matchCode : ∀ i j, rel i j → common i j (f i) = common i j (f j))
    (sep : ∀ i j, rel i j → ∀ x y, common i j x = common i j y → x = y)
    {i j : Chart} (path : LocalPath rel i j) : f i = f j := by
  induction path with
  | refl => rfl
  | tail path edge ih => exact ih.trans (sep _ _ edge _ _ (matchCode _ _ edge))

/- A direction can be paid twice if both missing alternatives can be
   selected independently. The cubic part has the extra b in Z. -/
theorem extension_fees :
    3*(6*6 + 6*(6-1)^3) = (2358:Nat) ∧
    3*(6 + 6*(6-1)) = (108:Nat) ∧
    3*(6*5 + 6*5*4^2) = (1530:Nat) ∧ 3*(6*5*4*2) = (720:Nat) := by decide
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.chain
#print axioms Spectrum.History.Counter.exact₂
#print axioms Spectrum.History.Counter.same_class
#print axioms Spectrum.History.Counter.every_period
#print axioms Spectrum.History.Counter.period_sub
#print axioms Spectrum.History.Counter.exact₁
#print axioms Spectrum.History.Counter.glue_along
#print axioms Spectrum.History.Counter.extension_fees
