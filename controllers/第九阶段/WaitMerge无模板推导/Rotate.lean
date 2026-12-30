import VisibleArc
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

def rebase (x : Counts I) (v : N.valid x) : Net I where
  names:=N.names
  all:=N.all
  d i j:=N.d i j+x i-x j
  zero:=by intro i;rw [N.zero];omega
  pos:=by intro i j;have:=v i j;omega
  tri:=by intro i k j;have:=N.tri i k j;omega
  live:=by intro i j ne;have:=N.live i j ne;omega

omit [DecidableEq I] in
theorem cap_same {x : Counts I} (v : N.valid x) (i j : I) :
    (N.rebase x v).cap i j = N.cap i j := by
  simp [cap,rebase];omega

omit [DecidableEq I] in
theorem arcs_same {x : Counts I} (v : N.valid x) (i j : I) :
    (N.rebase x v).cover i j ↔ N.cover i j := by
  simp only [cover,rebase]
  exact and_congr_right' (forall_congr' fun _=>imp_congr_right fun _=>
    imp_congr_right fun _=>by omega)

omit [DecidableEq I] in
theorem one_same {x : Counts I} (v : N.valid x) (j : I) :
    (N.rebase x v).one j ↔ N.one j := by
  change (∀ i, (N.rebase x v).cover i j → (N.rebase x v).cap i j=1) ↔
    (∀ i, N.cover i j → N.cap i j=1)
  simp only [N.cap_same,N.arcs_same]

def vacant (j b : I) : Counts I :=
  fun i => max (-N.d i j) (1-N.d b j-N.d i b)

omit [DecidableEq I] in
theorem vacant_valid (j b : I) : N.valid (N.vacant j b) := by
  intro i k
  have t:=N.tri i k j
  have s:=N.tri i k b
  unfold vacant
  omega

/-- A unit peer can always be placed just after a chosen target, leaving
    every other cover predecessor just before it. -/
theorem choose_return {j b : I} (pair : N.cap b j=1) :
    ∃ x, N.Walk (fun _=>0) x ∧ ∃ v : N.valid x,
       (N.rebase x v).d j b = 0 ∧ (N.rebase x v).d b j=1 ∧
       ∀ i, N.cover i j → i≠b → (N.rebase x v).d i j=0 := by
  have vv:=N.vacant_valid j b
  obtain ⟨n,w⟩:=N.translate vv
  have xb : N.vacant j b b=1-N.d b j := by
    simp [vacant,N.zero]
    omega
  unfold cap at pair
  have xj : N.vacant j b j=0 := by
    simp [vacant,N.zero]
    omega
  refine ⟨_,w,N.walk_valid w (fun i k => by simpa using N.pos i k),?_,?_,?_⟩
  · simp [rebase,xb,xj];omega
  · simp [rebase,xb,xj];omega
  · intro i c ib
    have bj : b≠j := by
      intro e;subst b;rw [N.zero] at pair;omega
    have k:=c.2 b (Ne.symm ib) bj
    simp [rebase,vacant,N.zero]
    omega

end WM.Lag.Net
#print axioms WM.Lag.Net.cap_same
#print axioms WM.Lag.Net.arcs_same
#print axioms WM.Lag.Net.one_same
#print axioms WM.Lag.Net.vacant_valid
#print axioms WM.Lag.Net.choose_return

