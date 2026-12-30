import LagGate

namespace WM.Lag.Net
variable {I : Type} (N : Net I)

def cap (i j : I) := N.d i j + N.d j i

def separates (j : I) (read : I → Prop) :=
  ∀ x y, N.valid x → N.valid y → x j % 2=y j % 2 →
    (∀ i, read i → x i % 2=y i % 2) → (N.ready x j ↔ N.ready y j)

theorem siblings {i k j : I} (a : N.cover i j) (b : N.cover k j)
    (ik : i≠k) : 2 ≤ N.cap i k := by
  have x:=a.2 k (Ne.symm ik) b.1
  have y:=b.2 i ik a.1
  unfold cap
  omega

def advance (i : I) : Counts I :=
  fun u => max (N.d i u) (2-N.d u i)

theorem upper_valid (i : I) : N.valid (N.d i) := by
  intro a b
  have := N.tri i a b
  omega

theorem advance_valid (i : I) : N.valid (N.advance i) := by
  intro a b
  have l:=N.tri i a b
  have h:=N.tri a b i
  unfold advance
  omega

theorem advanced {i j : I} (a : N.cover i j) (wide : 2 ≤ N.cap i j) :
    ¬N.ready (N.d i) j ∧ N.ready (N.advance i) j := by
  constructor
  · intro z
    have h:=z i a.1
    rw [N.zero] at h
    omega
  · rw [N.reduced (N.advance_valid i)]
    intro k b
    unfold advance
    unfold cap at wide
    by_cases h : k=i
    · subst k
      rw [N.zero]
      omega
    have t:=a.2 k h b.1
    omega

/-- For every wide incoming arc, every successful Boolean decoder
    reads a non-predecessor joined to the wide source by a unit pair. -/
theorem extra {i j : I} (a : N.cover i j) (wide : 2 ≤ N.cap i j)
    (read : I → Prop) (ok : N.separates j read) :
    ∃ k, read k ∧ k≠i ∧ k≠j ∧ ¬ N.cover k j ∧ N.cap i k=1 := by
  apply Classical.byContradiction
  intro no
  have p:=N.advanced a wide
  apply p.1
  apply (ok _ _ (N.upper_valid i) (N.advance_valid i) ?_ ?_).mpr p.2
  · unfold cap at wide
    unfold advance
    omega
  · intro k r
    by_cases ki : k=i
    · subst k
      simp [advance,N.zero]
      decide
    have l:=N.live i k (Ne.symm ki)
    have more : 2 ≤ N.cap i k := by
      by_cases kj : k=j
      · subst k; exact wide
      by_cases b : N.cover k j
      · exact N.siblings a b (Ne.symm ki)
      have t : N.cap i k ≠ 1:=fun h => no ⟨k,r,ki,kj,b,h⟩
      unfold cap at *
      omega
    unfold cap at more
    unfold advance
    omega

theorem necessary [DecidableEq I] {j : I} (read : I → Prop) (ok : N.separates j read)
    {i : I} (a : N.cover i j) : read i := by
  have h:=N.required a (fun k => read k ∨ k=j) (by
    intro x y vx vy eq
    apply ok x y vx vy
    · rw [eq j (Or.inr rfl)]
    · intro u r
      rw [eq u (Or.inl r)])
  exact h.resolve_right a.1

theorem sharp (j : I) :
    N.separates j (fun i => N.cover i j) ↔ N.one j := by
  constructor
  · intro h i a
    have l:=N.live i j a.1
    apply Classical.byContradiction
    intro fail
    have wide : 2 ≤ N.cap i j := by unfold cap; omega
    obtain ⟨_,p,_,_,n,_⟩:=N.extra a wide _ h
    exact n p
  · intro safe x y vx vy eq same
    rw [N.reduced vx,N.reduced vy]
    have localEq (i : I) (a : N.cover i j) : x j-x i=y j-y i := by
      have h:=safe i a
      have z:=same i a
      have u:=vx i j
      have v:=vy i j
      have w:=vx j i
      have t:=vy j i
      omega
    constructor
    · intro ok i a
      rw [←localEq i a]
      exact ok i a
    · intro ok i a
      rw [localEq i a]
      exact ok i a

end WM.Lag.Net
#print axioms WM.Lag.Net.siblings
#print axioms WM.Lag.Net.necessary
#print axioms WM.Lag.Net.extra
#print axioms WM.Lag.Net.sharp

