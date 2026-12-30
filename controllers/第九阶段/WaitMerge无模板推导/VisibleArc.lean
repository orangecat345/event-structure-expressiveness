import Restrict
import LagWires
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

omit [DecidableEq I] in
/-- A shortest route to j ends in a cover. No path enumeration. -/
theorem last_arc {k j : I} (kj : k≠j) :
    ∃ i, N.cover i j ∧ N.via j k i := by
  apply Classical.byContradiction
  intro no
  have a : N.ready (N.d k) j := by
    rw [N.reduced (N.upper_valid k)]
    intro i e
    have t:=N.tri k i j
    have g : N.d k j ≠ N.d k i + N.d i j := fun h => no ⟨i,e,h⟩
    omega
  have t:=a k kj
  rw [N.zero] at t
  omega

omit [DecidableEq I] in
theorem star {i k j : I} (ok : N.one j)
    (a : N.cover i j) (b : N.cover k j) (ik : i≠k) :
    N.d i k=N.d i j+N.d j k := by
  have l:=a.2 k (Ne.symm ik) b.1
  have w:=ok k b
  have t:=N.tri i j k
  omega

omit [DecidableEq I] in
theorem shadow_uncovered (A : I → Prop) (i j : I) :
    N.miss A j i ↔
      i≠j ∧ ∀ k, A k → k≠j → N.d i j < N.d i k+N.d k j := by
  unfold miss via
  constructor
  · rintro ⟨ij,h⟩
    exact ⟨ij,fun k ak kj => by have :=h k ak kj; have q:=N.tri i k j; omega⟩
  · exact fun g => ⟨g.1,fun k ak kj=>Int.ne_of_lt (g.2 k ak kj)⟩

omit [DecidableEq I] in
theorem saturated {A : I → Prop} {i j : I} (h : ∀ k, N.cover k j → A k) (ij : i≠j) :
    N.cover i j ↔ ∀ k, A k → k≠i → k≠j → N.d i j < N.d i k + N.d k j := by
  refine ⟨fun c k _ g => c.2 k g,fun r => ?_⟩
  obtain ⟨k,e,p⟩:=N.last_arc ij
  by_cases u : k=i
  · exact u ▸ e
  · exact False.elim ((Int.ne_of_lt (r k (h _ e) u e.1)) p)

/-- The conjunction of projected commands, with a common identity and
    separate local views, recovers the original command precisely when
    every cover is observed by at least one such component. -/
theorem product {K : Type} (A : K → I → Prop) (j : I) :
    (∀ x, N.Walk (fun _=>0) x →
      ((∀ k, N.projected (A k) x j) ↔ N.ready x j)) ↔
      ∀ i, N.cover i j → ∃ k, A k i := by
  rw [←N.instantaneous]
  have g (x : Counts I) : (∀ k, N.projected (A k) x j) ↔
      N.projected (fun i=> ∃ k, A k i) x j := by
    exact ⟨fun h i a => by obtain ⟨k,s⟩:=a;exact h k i s, fun h k i a => h i ⟨k,a⟩⟩
  exact ⟨fun h x w=>(g x).symm.trans (h x w),fun h x w=>(g x).trans (h x w)⟩

omit [DecidableEq I] in
/-- Any picked non-final vertex is dominated, for coverage, by a
    last arc. Works for any directed distance, regardless of capacity. -/
theorem replace {i j : I} (ij : i≠j) :
    ∃ k, N.cover k j ∧ ∀ u, N.via j u i → N.via j u k := by
  obtain ⟨k,e,h⟩:=N.last_arc ij
  exact ⟨k,e,fun _ v => N.via_trans v h⟩

end WM.Lag.Net
#print axioms WM.Lag.Net.last_arc
#print axioms WM.Lag.Net.star
#print axioms WM.Lag.Net.saturated
#print axioms WM.Lag.Net.product
#print axioms WM.Lag.Net.replace

