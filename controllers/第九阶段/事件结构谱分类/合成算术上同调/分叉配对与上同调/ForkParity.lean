import ForkTransport
namespace Spectrum.History.Counter

namespace Fork

variable {I J U V : Type}
def switch (D : I → J → Bool) (a : I → Bool) (b : J → Bool) :=
  fun i j => (D i j ^^ a i) ^^ b j

def square (D : I → J → Bool) (i h : I) (j k : J) :=
  (D i j ^^ D i k) ^^ (D h j ^^ D h k)

def tree (D : I → J → Bool) (h : I) (k : J) := fun i j => square D i h j k

def Flat (D : I → J → Bool) := ∃ (a : I → Bool) (b : J → Bool), ∀ i j, D i j = ((a i) ^^ (b j))

theorem cancel4 (a b c d x y s t : Bool) :
    ((((a ^^ x) ^^ s) ^^ ((b ^^ x) ^^ t)) ^^ (((c ^^ y) ^^ s) ^^ ((d ^^ y) ^^ t))) =
       ((a ^^ b) ^^ (c ^^ d)) := by
  revert a b c d x y s t
  decide

theorem gauge (D : I → J → Bool) (a : I → Bool) (b : J → Bool) (h : I) (k : J) :
    tree (switch D a b) h k = tree D h k := by
  funext i j
  exact cancel4 _ _ _ _ _ _ _ _

theorem coboundary (D : I → J → Bool) (h : I) (k : J) :
    Flat D ↔ ∀ i j, tree D h k i j = false := by
  constructor
  · rintro ⟨a,b,H⟩ i j
    unfold tree square
    rw [H,H,H,H]
    cases a i <;> cases a h <;> cases b j <;> cases b k <;> rfl
  · intro f
    refine ⟨fun i => D i k,fun j => D h j ^^ D h k,?_⟩
    intro i j
    have g := f i j
    unfold tree square at g
    cases a : D i j <;> cases b : D i k <;> cases c : D h j <;> cases d : D h k <;>
      simp [a,b,c,d] at g ⊢

theorem complete (D E : I → J → Bool) (h : I) (k : J) :
    tree D h k = tree E h k ↔ ∃ a b, switch D a b = E := by
  constructor
  · intro f
    have k₀ : Flat (fun i j => D i j ^^ E i j) := by
      apply (coboundary _ h k).mpr
      intro i j
      have e := congrFun (congrFun f i) j
      have p : ∀ a b c d s t u v : Bool,
         ((a ^^ b) ^^ (c ^^ d)) = ((s ^^ t) ^^ (u ^^ v)) →
         (((a ^^ s) ^^ (b ^^ t)) ^^ ((c ^^ u) ^^ (d ^^ v))) = false := by decide
      exact p _ _ _ _ _ _ _ _ e
    obtain ⟨a,b,g⟩ := k₀
    refine ⟨a,b,?_⟩
    funext i j
    have u : ∀ p q r t : Bool, (p ^^ q) = (r ^^ t) → ((p ^^ r) ^^ t) = q := by decide
    exact u _ _ _ _ (g i j)
  · rintro ⟨a,b,rfl⟩
    exact (gauge D a b h k).symm

theorem strict_flat {D : I → J → Bool} {C : I → J → Nat} {G : I → J → Prop}
    (z : Zone D C G) (g : ∀ i j, G i j) : Flat D := by
  obtain ⟨A,B,a,b,F⟩ := z
  refine ⟨a,b,?_⟩
  intro i j
  obtain ⟨p,q⟩ := (F i j).1 (g i j)
  exact (F i j).2.1 p q

def tensor (D : I → J → Bool) (E : U → V → Bool) :=
  fun (x : I × U) (y : J × V) => D x.1 y.1 ^^ E x.2 y.2

theorem xor4 (a b c d e f g h : Bool) :
    (((a ^^ e) ^^ (b ^^ f)) ^^ ((c ^^ g) ^^ (d ^^ h))) =
    (((a ^^ b) ^^ (c ^^ d)) ^^ ((e ^^ f) ^^ (g ^^ h))) := by
  revert a b c d e f g h
  decide

theorem tensor_square (D : I → J → Bool) (E : U → V → Bool)
    (i h : I) (j k : J) (x y : U) (s t : V) :
    square (tensor D E) (i,x) (h,y) (j,s) (k,t) =
      (square D i h j k ^^ square E x y s t) :=
  xor4 _ _ _ _ _ _ _ _

theorem row_lift {D : I → J → Bool} {E : U → V → Bool}
    {i h : I} {j k : J} {x y : U} {s : V}
    (p : square (tensor D E) (i,x) (h,y) (j,s) (k,s) = false) :
    square D i h j k = false := by
  rw [tensor_square] at p
  simpa [square] using p

theorem column_lift {D : I → J → Bool} {E : U → V → Bool}
    {i : I} {j k : J} {x y : U} {s t : V}
    (p : square (tensor D E) (i,x) (i,y) (j,s) (k,t) = false) :
    square E x y s t = false := by
  rw [tensor_square] at p
  simpa [square] using p

theorem fiber_price {a b i j u v r s : Nat}
    (p : a ≤ i*u) (q : b ≤ j*v) (d : i*j ≤ r) (e : u*v ≤ s) :
    a*b ≤ r*s := by
  apply Nat.le_trans (Nat.mul_le_mul p q)
  rw [Nat.mul_assoc,← Nat.mul_assoc u j v,Nat.mul_comm u j,Nat.mul_assoc j u v,
      ← Nat.mul_assoc i j (u*v)]
  exact Nat.mul_le_mul d e

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.cancel4
#print axioms Spectrum.History.Counter.Fork.gauge
#print axioms Spectrum.History.Counter.Fork.coboundary
#print axioms Spectrum.History.Counter.Fork.complete
#print axioms Spectrum.History.Counter.Fork.strict_flat
#print axioms Spectrum.History.Counter.Fork.xor4
#print axioms Spectrum.History.Counter.Fork.tensor_square
#print axioms Spectrum.History.Counter.Fork.row_lift
#print axioms Spectrum.History.Counter.Fork.column_lift
#print axioms Spectrum.History.Counter.Fork.fiber_price
