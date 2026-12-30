import ForkTile
namespace Spectrum.History.Counter

namespace Fork
open scoped Classical

variable {I J : Type}
variable {X : I → Side} {Y : J → Side} {D : I → J → Bool}
variable {C : I → J → Nat} {G : I → J → Prop}

def Zone (D : I → J → Bool) (C : I → J → Nat) (G : I → J → Prop) :=
  ∃ (A : I → Prop) (B : J → Prop) (a : I → Bool) (b : J → Bool),
    ∀ i j, (G i j → A i ∧ B j) ∧
    (A i → B j → D i j = (a i ^^ b j)) ∧
    cellCost (tax (¬A i)) (tax (¬B j)) ≤ C i j

theorem prevents (x : Side) (u : Wide x false) (v : Wide x true) : False :=
  x.exclusive u v

noncomputable def pick (x : Side) (r : Bool) : Bool := decide (x.lab r true)

theorem pick_ok {x : Side} {r} (n : ¬ Blank x r) : x.lab r (pick x r) := by
  by_cases h : x.lab r true
  · simp [pick,h]
  · have f : x.lab r false := by
      apply Classical.byContradiction
      intro l
      apply n
      rintro ⟨s,u⟩
      cases s <;> contradiction
    simpa [pick,h]

theorem uniform (H : ∀ i j, Tile (X i) (Y j) (D i j) (C i j) (G i j)) {r}
    (a : ∀ i, ¬Wide (X i) r) (b : ∀ j, ¬Wide (Y j) r) : Zone D C G := by
  refine ⟨fun i => ¬Blank (X i) r, fun j => ¬Blank (Y j) r,
    fun i => pick (X i) r, fun j => pick (Y j) r,?_⟩
  intro i j
  refine ⟨fun g => (H i j).hit g r, fun u v =>
    (H i j).align r (a i) (b j) _ _ (pick_ok u) (pick_ok v), ?_⟩
  simpa [tax] using (H i j).budget r (a i) (b j)

theorem complementary {y : Side} (f : ∀ r, ¬Wide y r) (g : ∀ s, ∃ r, y.rim r s) :
    ∃ t, ∀ r, y.lab r (t ^^ r) := by
  obtain ⟨a,A⟩ := g false
  obtain ⟨b,B⟩ := g true
  have n : a≠b := by rintro rfl; exact f a ⟨A,B⟩
  refine ⟨a,?_⟩
  intro r
  apply y.keep
  cases a <;> cases b <;> cases r <;> first | contradiction | exact A | exact B

theorem remove_shift {d x y r : Bool} (h : d = (x ^^ (y ^^ r))) :
    d = ((x ^^ r) ^^ y) := by
  rw [h,Bool.xor_assoc,Bool.xor_comm y r]

theorem alternate (H : ∀ i j, Tile (X i) (Y j) (D i j) (C i j) (G i j))
    (p : ∀ r, ∃ i, Wide (X i) r) : Zone D C G := by
  have b : ∀ j r, ¬Wide (Y j) r := by
    intro j r w
    obtain ⟨i,u⟩ := p (!r)
    have := (H i j).cross _ _ u w
    cases r <;> contradiction
  obtain ⟨i₀,w₀⟩ := p false
  have words : ∀ j, ∃ t, ∀ r, (Y j).lab r (t ^^ r) :=
    fun j => complementary (b j) ((H i₀ j).right false w₀)
  let t : J → Bool := fun j => Classical.choose (words j)
  let r : I → Bool := fun i => decide (Wide (X i) false)
  have a : ∀ i, ¬Wide (X i) (r i) := by
    intro i
    by_cases u : Wide (X i) false
    · have kn : ¬ Wide (X i) true := by
        intro v
        exact prevents (X i) u v
      simpa [r,u] using kn
    · simp [r,u]
  refine ⟨fun i => ¬Blank (X i) (r i),fun _ => True,
    fun i => pick (X i) (r i) ^^ r i,t,?_⟩
  intro i j
  refine ⟨fun g => ⟨((H i j).hit g (r i)).1,trivial⟩,?_,?_⟩
  · intro u _
    exact remove_shift ((H i j).align _ (a i) (b j _) _ _ (pick_ok u)
      ((Classical.choose_spec (words j)) (r i)))
  · have free : ¬Blank (Y j) (r i) := fun h => h ⟨_,Classical.choose_spec (words j) (r i)⟩
    simpa [tax,free] using (H i j).budget (r i) (a i) (b j _)

theorem reverse_zone (g : Zone (fun j i => D i j) (fun j i => C i j) (fun j i => G i j)) :
    Zone D C G := by
  obtain ⟨A,B,a,b,H⟩ := g
  refine ⟨B,A,b,a,?_⟩
  intro i j
  obtain ⟨s,t,u⟩ := H j i
  refine ⟨fun h => (s h).symm, fun m n => (t n m).trans (Bool.xor_comm _ _), ?_⟩
  dsimp [cellCost] at u ⊢
  omega

theorem rectangle (H : ∀ i j, Tile (X i) (Y j) (D i j) (C i j) (G i j)) :
    Zone D C G := by
  by_cases a : ∀ r, ∃ i, Wide (X i) r
  · exact alternate H a
  by_cases b : ∀ r, ∃ j, Wide (Y j) r
  · exact reverse_zone (alternate (fun j i => transposed (H i j)) b)
  obtain ⟨r,u⟩ := Classical.not_forall.mp a
  have ux : ∀ i, ¬Wide (X i) r := fun i h => u ⟨i,h⟩
  by_cases k : ∃ j, Wide (Y j) r
  · obtain ⟨j,v⟩ := k
    have uy : ∀ l, ¬Wide (Y l) (!r) := by
      intro l w
      exact b (fun t => by
        by_cases e : t=r
        · rw [e]; exact ⟨j,v⟩
        · have f : t = (!r) := by cases r <;> cases t <;> first | contradiction | rfl
          rw [f]; exact ⟨l,w⟩)
    apply uniform H _ uy
    intro i w
    have := (H i j).cross _ _ w v
    cases r <;> contradiction
  exact uniform H ux (fun j w => k ⟨j,w⟩)

end Fork
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Fork.prevents
#print axioms Spectrum.History.Counter.Fork.pick_ok
#print axioms Spectrum.History.Counter.Fork.uniform
#print axioms Spectrum.History.Counter.Fork.complementary
#print axioms Spectrum.History.Counter.Fork.remove_shift
#print axioms Spectrum.History.Counter.Fork.alternate
#print axioms Spectrum.History.Counter.Fork.reverse_zone
#print axioms Spectrum.History.Counter.Fork.rectangle
