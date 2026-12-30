import VisibleArc
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

def truncates (h : Counts I) (M : Net I) :=
  ∀ i j, min (h j) (N.d i j)=min (h j) (M.d i j)

def identified (h : Counts I) :=
  ∀ M : Net I, M.valid h → N.truncates h M → ∀ i j, N.d i j=M.d i j

def localDepth (j : I) (w : Int) :=
  1≤w ∧ (∀ i, N.d i j ≤ w) ∧ (∀ i, N.cover i j → N.d i j < w)

omit [DecidableEq I] in
theorem along_direct (M : Net I) (h : ∀ u v, N.cover u v → M.d u v ≤ N.d u v)
    (i j : I) : M.d i j ≤ N.d i j := by
  apply Classical.byContradiction
  intro bad
  have v:=N.upper_valid i
  obtain ⟨b,_,miss,first⟩:=minimal N.names (fun t => ¬ M.d i t ≤ N.d i t)
    (N.before (N.d i)) (N.before_trans v) (fun _ h=>h.1 rfl)
    ⟨j,N.all j,bad⟩
  have ib : i≠b := by intro e;subst b;simp [N.zero,M.zero] at miss
  obtain ⟨u,c,w⟩:=N.last_arc ib
  have p : N.before (N.d i) u b := ⟨c.1,by unfold via at w;omega⟩
  have q : M.d i u ≤ N.d i u :=
    Classical.byContradiction (fun z=>first u (N.all u) z p)
  have r:=M.tri i u b
  have e:=h u b c
  unfold via at w
  omega

def clipped (h : Counts I) (pos : ∀ i, 1≤h i) (v : N.valid h) : Net I where
  names:=N.names
  all:=N.all
  d i j:=min (h j) (N.d i j)
  zero:=by intro i;have :=pos i; rw [N.zero];omega
  pos:=by intro i j;have :=pos j;have b:=N.pos i j;omega
  tri:=by
    intro i j k
    have a:=N.pos i j
    have b:=pos j
    have c:=v j k
    have d:=N.tri i j k
    omega
  live:=by
    intro i j ij
    have a:=N.pos i j
    have b:=N.pos j i
    have c:=pos i
    have d:=pos j
    have r:=N.live i j ij
    omega

def enlarge (a b : I) (c : N.cover a b) : Net I where
  names:=N.names
  all:=N.all
  d i j:=N.d i j + if i=a ∧ j=b then 1 else 0
  zero:=by intro i; have :=c.1;rw [N.zero];split <;> grind
  pos:=by intro i j;have :=N.pos i j;split <;> omega
  tri:=by
    intro i j k
    have more : i=a ∧ k=b → N.d i k + 1 ≤ N.d i j + N.d j k ∨
        (i=a ∧ j=b) ∨ (j=a ∧ k=b) := by
      rintro ⟨rfl,rfl⟩
      by_cases r : j=i
      · exact .inr (.inr ⟨r,rfl⟩)
      by_cases s : j=k
      · exact .inr (.inl ⟨rfl,s⟩)
      exact .inl (by have :=c.2 j r s;omega)
    have t:=N.tri i j k
    split <;> split <;> split <;> grind
  live:=by
    intro i j ij
    have :=N.live i j ij
    split <;> split <;> omega

theorem unique_prefix {h : Counts I} (pos : ∀ i,1≤h i) (v : N.valid h) :
    N.identified h ↔ ∀ j, N.localDepth j (h j) := by
  constructor
  · intro u
    have limit : ∀ i j, N.d i j ≤ h j := by
      let T:=N.clipped h pos v
      have validT : T.valid h := by
        intro i j
        have a:=pos i
        have b:=v i j
        simp only [T,clipped]
        omega
      have eq:=u T validT (by intro i j;simp only [T,clipped];omega)
      intro i j
      have g:=eq i j
      simp only [T,clipped] at g
      omega
    intro j
    refine ⟨pos j,fun i=>limit i j,?_⟩
    intro i c
    apply Classical.byContradiction
    intro bad
    let M:=N.enlarge i j c
    have validM : M.valid h := by
      intro a b
      have :=v a b
      simp only [M,enlarge];split <;> omega
    have eq:=u M validM (by
      intro a b
      simp only [M,enlarge]
      split
      · next t => rw [t.1,t.2];omega
      · omega)
    have t:=eq i j
    simp [M,enlarge] at t
    omega
  · intro t M _ a i j
    have lo:=a i j
    have r:=(t j).2.1 i
    have g : ∀ u v, N.cover u v → M.d u v ≤ N.d u v := by
      intro u v c
      have e:=a u v
      have z:=(t v).2.2 u c
      omega
    have more:=N.along_direct M g i j
    omega

end WM.Lag.Net
#print axioms WM.Lag.Net.along_direct
#print axioms WM.Lag.Net.unique_prefix

