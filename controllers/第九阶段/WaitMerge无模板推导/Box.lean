import Horizon
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

omit [DecidableEq I] in
theorem same_box {h : Counts I} (v : N.valid h) (M : Net I) (w : M.valid h)
    (p : ∀ i, 0≤h i) :
    (∀ x, N.rangeBox h x ↔ M.rangeBox h x) ↔ N.truncates h M := by
  constructor
  · intro g i j
    obtain ⟨x,r,a,t⟩:=(N.peak_prefix v p i j).2
    obtain ⟨y,s,b,u⟩:=(M.peak_prefix w p i j).2
    have l:=(M.peak_prefix w p i j).1 x ((g x).mp r) a
    have k:=(N.peak_prefix v p i j).1 y ((g y).mpr s) b
    omega
  · intro f x
    have le (P Q : Net I) (e : P.truncates h Q) (r : P.rangeBox h x) : Q.rangeBox h x := by
      refine ⟨?_,r.2⟩
      intro i j
      have a:=r.2.2 j
      have b:=r.2.1 i
      have c:=r.1 i j
      have d:=e i j
      omega
    exact ⟨le _ _ f,le _ _ (fun i j => (f i j).symm)⟩

theorem classification_box {h : Counts I} (p : ∀ i, 1≤h i) (v : N.valid h) :
    (∀ M : Net I, M.valid h → (∀ x, N.rangeBox h x ↔ M.rangeBox h x) →
      ∀ i j, N.d i j=M.d i j) ↔ ∀ i, N.horizon i≤h i := by
  rw [←(N.minimum_prefix p v).2]
  have u (i:I) : 0≤h i := by have:=p i;omega
  exact ⟨fun g M w a=>g M w ((N.same_box v M w u).mpr a),
    fun g M w a=>g M w ((N.same_box v M w u).mp a)⟩

end WM.Lag.Net
#print axioms WM.Lag.Net.same_box
#print axioms WM.Lag.Net.classification_box

