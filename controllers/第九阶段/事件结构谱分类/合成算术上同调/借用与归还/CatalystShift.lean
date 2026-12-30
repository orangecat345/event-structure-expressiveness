import FaceOrder
namespace Spectrum.History.Counter
namespace Catalytic

/-- Positive finite tails, extended as constant to the left. -/
structure Tail where
  f : Int → Nat
  decreasing : ∀ i, f (i+1) ≤ f i
  first : 0 < f 0
  ends : ∃ n : Nat, f n = 0

theorem Tail.last (t : Tail) : ∃ i : Int, 0 < t.f i ∧ t.f (i+1) = 0 := by
  have p : ∀ n : Nat, t.f n = 0 → ∃ i : Int, 0 < t.f i ∧ t.f (i+1) = 0 := by
    intro n
    induction n with
    | zero => simpa using (fun u : t.f 0 = 0 => (Nat.ne_of_gt t.first u).elim :
        t.f 0 = 0 → ∃ i : Int, 0 < t.f i ∧ t.f (i+1) = 0)
    | succ n ih =>
      intro q
      by_cases a : t.f n = 0
      · exact ih a
      · exact ⟨n, Nat.pos_of_ne_zero a, by simpa using q⟩
  obtain ⟨n,a⟩ := t.ends
  exact p n a

/-- Sum the shifted tails for the degrees, repeated by coefficient. -/
def sh (D : List Nat) (t : Tail) (i : Int) := (D.map (fun d : Nat => t.f (i-d))).sum

theorem afterLast (t : Tail) {i : Int} (p : t.f i = 0) {j : Int} (b : i ≤ j) :
    t.f j = 0 := by
  suffices h : ∀ n : Nat, t.f (i+n) = 0 by
    have z : i + ((j-i).toNat : Int) = j := by omega
    exact z ▸ h (j-i).toNat
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
    have q := t.decreasing (i+n)
    rw [ih] at q
    simpa [Int.add_assoc] using Nat.eq_zero_of_le_zero q

theorem shiftEmpty (D : List Nat) (t : Tail) (i : Int) (m : Nat)
    (p : t.f (i+1) = 0) (low : ∀ d ∈ D, d < m) : sh D t (i+m) = 0 := by
  induction D with
  | nil => simp [sh]
  | cons d D ih =>
    have a := low d (.head _)
    have u := afterLast t p (j := i+m-d) (by omega)
    have b := ih (fun k g => low k (.tail _ g))
    simp only [sh,List.map_cons,List.sum_cons,u,Nat.zero_add] at *
    exact b

theorem shiftContains (D : List Nat) (t : Tail) (i : Int)
    (m : Nat) (q : m ∈ D) : t.f i ≤ sh D t (i+m) := by
  induction D with
  | nil => contradiction
  | cons d D ih =>
    simp only [sh,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp q with eq|a
    · subst d
      simp
    · exact Nat.le_trans (ih a) (Nat.le_add_left _ _)

theorem highestPower (P Q : List Nat) (t : Tail) (m : Nat)
    (use : m ∈ P) (h : ∀ i, sh P t i ≤ sh Q t i) : ∃ d ∈ Q, m ≤ d := by
  obtain ⟨i,g,z⟩ := t.last
  apply Classical.byContradiction
  intro no
  have a := Nat.le_trans (shiftContains P t i m use) (h _)
  have all : ∀ d ∈ Q, d < m := fun d p => Nat.lt_of_not_le fun l => no ⟨d,p,l⟩
  rw [shiftEmpty Q t i m z all] at a
  omega

/-- h + A² cannot use any finite, nonempty catalyst to reach (h+1) A. -/
theorem twoEndpoint (h : Nat) (t : Tail) :
    ¬∀ i, h * t.f i + t.f (i-2) ≤ (h+1) * t.f (i-1) := by
  intro p
  obtain ⟨j,a,b⟩ := t.last
  have c := p (j+2)
  rw [show j+2-1 = j+1 by omega, show j+2-2 = j by omega,b,Nat.mul_zero] at c
  omega

open FaceSpectrum
/-- Keeping the auxiliary coordinate pointwise cannot loosen pullback. -/
theorem pointwise {X Y C : Type} {K : Faces X} {L : Faces Y} {J : Faces C}
    (c : C) (f : X × C → Y × C)
    (same : ∀ x, (f (x,c)).2 = c)
    (m : Pull (JoinFaces K J) (JoinFaces L J) f) :
    Pull K L (fun x => (f (x,c)).1) := by
  intro s a
  let u := fun p : Y × C => s p.1 ∧ p.2 = c
  have q : (JoinFaces L J).ok u := by
    constructor
    · exact L.down a (by rintro i ⟨z,k,rfl⟩; exact k.1)
    · apply J.small
      rintro _ _ ⟨z,d,rfl⟩ ⟨w,e,rfl⟩
      exact d.2.trans e.2.symm
  apply K.down (m u q).1
  intro x y
  exact ⟨(x,c),⟨y,same x⟩,rfl⟩

end Catalytic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Catalytic.Tail.last
#print axioms Spectrum.History.Counter.Catalytic.afterLast
#print axioms Spectrum.History.Counter.Catalytic.shiftEmpty
#print axioms Spectrum.History.Counter.Catalytic.shiftContains
#print axioms Spectrum.History.Counter.Catalytic.highestPower
#print axioms Spectrum.History.Counter.Catalytic.twoEndpoint
#print axioms Spectrum.History.Counter.Catalytic.pointwise
