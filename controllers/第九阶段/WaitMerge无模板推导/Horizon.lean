import Prefix
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

noncomputable def askDepth (i j : I) := N.d i j + if N.cover i j then 1 else 0

def top (f : I → Int) : List I → Int
  | [] => 1
  | i::r => max (f i) (top f r)

omit [DecidableEq I] in
theorem top_iff (f : I → Int) (l : List I) (a : Int) :
    top f l ≤ a ↔ 1≤a ∧ ∀ i, i∈l → f i≤a := by
  induction l with
  | nil => simp [top]
  | cons i l ih =>
    simp only [top,List.mem_cons]
    have step : max (f i) (top f l) ≤ a ↔ f i≤a ∧ top f l≤a := by omega
    rw [step,ih]
    grind

noncomputable def horizon (j : I) := top (fun i => N.askDepth i j) N.names

omit [DecidableEq I] in
theorem depth (j : I) (w : Int) :
    N.horizon j≤w ↔ N.localDepth j w := by
  unfold horizon
  rw [top_iff]
  constructor
  · rintro ⟨a,g⟩
    refine ⟨a,?_,?_⟩
    · intro i
      have t:=g i (N.all i)
      unfold askDepth at t
      split at t <;> omega
    · intro i c
      have t:=g i (N.all i)
      rw [askDepth,ite_eq_left c] at t
      omega
  · rintro ⟨a,u,v⟩
    refine ⟨a,fun i _=>?_⟩
    have t:=u i
    unfold askDepth
    split
    · next c=>have :=v i c;omega
    · omega

omit [DecidableEq I] in
theorem at_depth (j : I) : N.localDepth j (N.horizon j) :=
  (N.depth j _).mp (Int.le_refl _)

omit [DecidableEq I] in
theorem feasible_depth : N.valid N.horizon := by
  intro i j
  by_cases ij : i=j
  · subst i; simp [N.zero]
  have b:=N.at_depth i
  have t : N.horizon j ≤ N.horizon i+N.d i j := by
    apply (N.depth _ _).mpr
    have p:=N.pos i j
    refine ⟨by have:=b.1;omega,?_,?_⟩
    · intro k
      have a:=b.2.1 k
      have z:=N.tri k i j
      omega
    · intro k c
      by_cases ik : i=k
      · subst k; have:=b.1;omega
      have a:=b.2.1 k
      have z:=c.2 i ik ij
      omega
  omega

theorem minimum_prefix {h : Counts I} (pos : ∀ i, 1≤h i) (v : N.valid h) :
    N.identified N.horizon ∧
    (N.identified h ↔ ∀ i, N.horizon i≤h i) := by
  refine ⟨(N.unique_prefix (fun i=>(N.at_depth i).1) N.feasible_depth).mpr N.at_depth,?_⟩
  rw [N.unique_prefix pos v]
  exact forall_congr' (fun i=>(N.depth i (h i)).symm)

def rangeBox (h : Counts I) (x : Counts I) :=
  N.valid x ∧ (∀ i, 0≤x i) ∧ (∀ i, x i≤h i)

omit [DecidableEq I] in
/-- Maximum observed in the finite rectangular prefix. -/
theorem peak_prefix {h : Counts I} (v : N.valid h) (p : ∀ i,0≤h i) (i j : I) :
    (∀ x, N.rangeBox h x → x i=0 → x j≤min (h j) (N.d i j)) ∧
    (∃ x, N.rangeBox h x ∧ x i=0 ∧ x j=min (h j) (N.d i j)) := by
  constructor
  · intro x ok t
    have a:=ok.1 i j
    have b:=ok.2.2 j
    omega
  · refine ⟨fun k=>min (h k) (N.d i k),⟨?_,?_,?_⟩,?_,rfl⟩
    · intro k a
      have r:=N.tri i k a
      have q:=v k a
      dsimp
      omega
    · intro k
      have a:=p k
      have b:=N.pos i k
      dsimp
      omega
    · intro k;dsimp;omega
    · have a:=p i
      simp only [N.zero]
      omega

end WM.Lag.Net
#print axioms WM.Lag.Net.depth
#print axioms WM.Lag.Net.feasible_depth
#print axioms WM.Lag.Net.minimum_prefix
#print axioms WM.Lag.Net.peak_prefix

