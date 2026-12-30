import OrbitColors
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

def only (N : Net I) (i x : I) :=
  N.cover i x ∧ ∀ j, N.cover j x → j=i

variable (B : Board N m)
theorem pureChild (big : spare I) (small : sharp B) {x : I}
    (c : only N i x) (t : Int) (h : 0≤t) (k : Fin m) :
    k∈B.pins x ↔ k=tone B x (t+N.d i x) ∨ k=tone B i t := by
  have f : full N x (t+N.d i x) := fun j e => by rw [c.2 j e];omega
  rw [exactColors B big small f k]
  constructor
  · rintro (v|⟨j,e,z⟩)
    · exact Or.inl v
    rw [c.2 j e] at z
    exact Or.inr (by simpa using z)
  rintro (v|z)
  · exact Or.inl v
  exact Or.inr ⟨i,c.1,by simpa using z⟩

theorem twoChildren (big : spare I) (small : sharp B) {x y : I} (ne : x≠y)
    (a : only N i x) (b : only N i y) : fixed B i := by
  intro t h
  have s := (pureChild B big small a t h (tone B i t)).mpr (Or.inr rfl)
  have u := (pureChild B big small b t h (tone B i t)).mpr (Or.inr rfl)
  rcases (pureChild B big small a 0 (by decide) _).mp s with v|e
  · rcases (pureChild B big small b 0 (by decide) _).mp u with w|e
    · have g:=a.1.2 _ (Ne.symm b.1.1) (Ne.symm ne)
      have f:=b.1.2 _ (Ne.symm a.1.1) ne
      have :=N.pos i x
      have :=N.pos i y
      exact False.elim (coexist B big ne (t:=0+N.d i x) (u:=0+N.d i y)
         (by omega) (by omega) (by omega) (by omega) (v.symm.trans w))
    exact e
  exact e

theorem passOn (big : spare I) (small : sharp B)
    (g : ∀ i, N.cover i j → fixed B i) (z : full N j 0) :
    fixed B j := by
  intro t h
  apply inherits B big small (fun i p => Int.le_trans (z i p) h) z
  intro i a
  have :=z i a
  rw [g _ a _ (by omega),g _ a _ (by omega)]

theorem atStart (big : spare I) (small : sharp B) (g : ∀ i, N.cover i j → fixed B i)
    (ht : Int) (h : full N j ht)
    (fresh : ∀ t, 0≤t → ∀ i, N.cover i j → tone B j t ≠ owner B i) : fixed B j := by
  have aux (t) (v : 0≤t) : tone B j t = tone B j ht := by
    have a : tone B j t ∈ B.pins j := by
      have unit := mustBeUnit B big (small j).choose_spec.1 (small j).choose_spec.2
      obtain ⟨i,ij⟩:=hasInput N big j
      have stop : ¬ N.ready (step (point N j t) j) j := by
        intro yes
        have k:=yes i ij.1
        have l:=(centerFit N j t).1 j i
        have :=unit i ij
        simp only [step,ite_true,ite_eq_right ij.1] at k
        omega
      exact onPin B (centerFit _ _ _) (stays (centerFit _ _ _) (centerReady _ _ v))
        (centerReady _ _ v) stop (B.move (centerFit _ _ _) (centerReady _ _ v))
    rcases (exactColors B big small h _).mp a with e|⟨i,ij,e⟩
    · exact e
    have :=h i ij
    exact False.elim (fresh _ v _ ij (e.trans (g _ ij _ (by omega))))
  intro t v
  exact (aux t v).trans (aux 0 (by decide)).symm
end WM.Orbit
#print axioms WM.Orbit.pureChild
#print axioms WM.Orbit.twoChildren
#print axioms WM.Orbit.passOn
#print axioms WM.Orbit.atStart

