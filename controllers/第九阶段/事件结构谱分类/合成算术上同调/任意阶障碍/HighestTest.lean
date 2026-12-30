import Std
namespace Spectrum.History.Counter
namespace Universal

variable {V : Type}

/-- The potential facets on n vertices miss one point. The top reduced
boundary equation at each ridge is c_i+c_j = 0 over the two-element field.
For n=2 the ridge is the augmentation. -/
def RidgeCycle (present : V → Prop) (c : V → Bool) :=
  (∀ i, c i = true → present i) ∧ (∀ i j, i ≠ j → c i = c j)

def TopImage (filled : Prop) (c : V → Bool) :=
  (∀ i, c i = false) ∨ (filled ∧ ∀ i, c i = true)

def Detect (present : V → Prop) (filled : Prop) :=
  ∃ c : V → Bool, RidgeCycle present c ∧ ¬ TopImage filled c

theorem sphereTest (v₀ : V) (present : V → Prop) (filled : Prop) :
    Detect present filled ↔ (∀ i, present i) ∧ ¬ filled := by
  constructor
  · rintro ⟨c,⟨avail,closed⟩,h⟩
    have all : ∀ i, c i = c v₀ := by
      intro i
      by_cases b : i = v₀
      · rw [b]
      · exact closed i v₀ b
    cases v : c v₀ with
    | false => exact False.elim (h (.inl (fun i => (all i).trans v)))
    | true =>
      have yes : ∀ i, c i = true := fun i => (all i).trans v
      exact ⟨fun i => avail i (yes i),fun g => h (.inr ⟨g,yes⟩)⟩
  · rintro ⟨has,h⟩
    refine ⟨fun _ => true,⟨fun i _ => has i,fun _ _ _ => rfl⟩,?_⟩
    rintro (empty|full)
    · exact Bool.noConfusion (empty v₀)
    · exact h full.1

def Down (K : (V → Prop) → Prop) :=
  ∀ {u w : V → Prop}, (∀ i, u i → w i) → K w → K u

def Missing (K : (V → Prop) → Prop) (U : V → Prop) :=
  ¬ K U ∧ ∀ W : V → Prop, (∀ i, W i → U i) → (∃ i, U i ∧ ¬ W i) → K W

/-- Use the subtype of the selected set, so no finiteness machinery or
enumeration order is needed for the top boundary equations. -/
theorem inducedTop {K : (V → Prop) → Prop} (down : Down K)
    (U : V → Prop) (x : {v // U v}) :
    Detect (fun v : {v // U v} => K (fun w => U w ∧ w ≠ v.val)) (K U) ↔ Missing K U := by
  rw [sphereTest x]
  constructor
  · rintro ⟨s,n⟩
    refine ⟨n,?_⟩
    rintro W le ⟨i,h,p⟩
    apply down _ (s ⟨i,h⟩)
    intro j g
    exact ⟨le j g,fun e => p (by change j = i at e; subst j; exact g)⟩
  · rintro ⟨n,s⟩
    refine ⟨fun v => s _ (fun _ y => y.1) ⟨v.val,v.property,?_⟩,n⟩
    exact fun w => w.2 rfl

/-- A test that never examines a whole high-arity clause cannot distinguish
    its insertion. -/
theorem untouched {clause : V → Prop} {K : (V → Prop) → Prop}
    {U : V → Prop} (miss : ∃ x, clause x ∧ ¬ U x) :
    (K U ∧ ¬ ∀ v, clause v → U v) ↔ K U := by
  obtain ⟨x,p,h⟩ := miss
  exact ⟨And.left,fun u => ⟨u,fun t => h (t x p)⟩⟩

def ColorClass {C : Type} (c : V → C) (s : C) (x : V) := c x = s

theorem tooFew {n r : Nat} (c : Nat → Bool) (h : 2*r ≤ n+1) :
    r ≤ ((List.range n).filter c).length ∨
    r ≤ ((List.range n).filter (fun i => !(c i))).length := by
  have p := (List.filter_append_perm c (List.range n)).length_eq
  rw [List.length_append,List.length_range] at p
  omega

theorem forcedColor {r : Nat} (pos : 0 < r) (c : Nat → Bool) :
    ∃ b, r ≤ ((List.range (2*r-1)).filter (fun j => c j == b)).length := by
  rcases tooFew (n:=2*r-1) (r:=r) c (by omega) with p|p
  · exact ⟨true,by simpa using p⟩
  · exact ⟨false,by simpa using p⟩

theorem onlyOneLarge {r : Nat} (pos : 0 < r) (c : Nat → Bool) :
    ¬ (r ≤ ((List.range (2*r-1)).filter c).length ∧
       r ≤ ((List.range (2*r-1)).filter (fun i => !(c i))).length) := by
  have p := (List.filter_append_perm c (List.range (2*r-1))).length_eq
  rw [List.length_append,List.length_range] at p
  omega

end Universal
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Universal.sphereTest
#print axioms Spectrum.History.Counter.Universal.inducedTop
#print axioms Spectrum.History.Counter.Universal.untouched
#print axioms Spectrum.History.Counter.Universal.tooFew
#print axioms Spectrum.History.Counter.Universal.forcedColor
#print axioms Spectrum.History.Counter.Universal.onlyOneLarge
