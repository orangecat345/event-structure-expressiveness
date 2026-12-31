import Std
/-! Local obstruction at width three. Uses no Mathlib. The reduction from
    named controllers, and chart incidence, are checked separately. -/
namespace WidthThree

abbrev Side := Bool
abbrev Corner := Bool × Bool

/-- A missing pair cannot have two separate witnesses in the projections
of one and the same code at 00. Witnesses need not occur on a rectangle. -/
def Forbidden {Q : Type} (R : Bool → Bool → Q → Prop) : Prop :=
  ∀ c i j, R false false c → R true j c → R i true c → False

theorem transport {Q T : Type}
    (R : Bool → Bool → Q → Prop) (push : Q → T)
    (at00 left right : T → Prop)
    (h00 : ∀ c, R false false c → at00 (push c))
    (hl : ∀ c j, R true j c → left (push c))
    (hr : ∀ c i, R i true c → right (push c))
    (absent : ∀ t, at00 t → left t → right t → False) :
    Forbidden R := by
  exact fun c i j a b d => absent (push c) (h00 c a) (hl c j b) (hr c i d)

theorem notFour (f : Corner → Fin 3) :
    ¬ (∀ a b, f a = f b → a = b) := by
  intro inj
  have h01 : f (false,false) ≠ f (false,true) :=
    fun h => (by decide : ((false,false) : Corner) ≠ (false,true)) (inj _ _ h)
  have h02 : f (false,false) ≠ f (true,false) :=
    fun h => (by decide : ((false,false) : Corner) ≠ (true,false)) (inj _ _ h)
  have h03 : f (false,false) ≠ f (true,true) :=
    fun h => (by decide : ((false,false) : Corner) ≠ (true,true)) (inj _ _ h)
  have h12 : f (false,true) ≠ f (true,false) :=
    fun h => (by decide : ((false,true) : Corner) ≠ (true,false)) (inj _ _ h)
  have h13 : f (false,true) ≠ f (true,true) :=
    fun h => (by decide : ((false,true) : Corner) ≠ (true,true)) (inj _ _ h)
  have h23 : f (true,false) ≠ f (true,true) :=
    fun h => (by decide : ((true,false) : Corner) ≠ (true,true)) (inj _ _ h)
  omega

/-- One code can certify at most one pair because opposite partners can be
distinguished. At most three codes need be available. No matching assumption. -/
theorem gap {Q : Type} (A : Q → Prop)
    (color : Corner → Q → Prop)
    (unique : ∀ a b q, A q → color a q → color b q → a = b)
    (encode : Q → Fin 3) (inj : ∀ q r, A q → A r → encode q = encode r → q = r) :
    ∃ a, ∀ q, A q → ¬ color a q := by
  classical
  apply Classical.byContradiction
  intro nope
  have cover : ∀ a, ∃ q, A q ∧ color a q := by
    intro a
    apply Classical.byContradiction
    intro e
    exact nope ⟨a,fun q h t => e ⟨q,h,t⟩⟩
  let c := fun a => Classical.choose (cover a)
  have ok : ∀ a, A (c a) ∧ color a (c a) := fun a => Classical.choose_spec (cover a)
  apply notFour (fun a => encode (c a))
  intro a b h
  have he := inj _ _ (ok a).1 (ok b).1 h
  exact unique a b (c b) (ok b).1 (he ▸ (ok a).2) (ok b).2

/-- A direct injection of the representatives selected for a charged cell.
take h₁,v₀,h₀, omitting a zero representative for each terminal axis. -/
theorem threeWitnesses {Q : Type} {R : Bool → Bool → Q → Prop}
    (no : Forbidden R) {h₁ v₀ h₀ : Q}
    (a : ∀ i, R i true h₁) (b : ∀ j, R false j v₀) (c : ∀ i, R i false h₀) :
    h₁ ≠ v₀ ∧ h₁ ≠ h₀ ∧ v₀ ≠ h₀ := by
  constructor
  · intro e
    subst h₁
    exact no v₀ false true (b false) (a true) (b true)
  constructor
  · intro e
    subst h₁
    exact no h₀ false false (c false) (c true) (a false)
  · intro e
    subst v₀
    exact no h₀ false false (c false) (c true) (b true)

theorem onePre {Q : Type} {R : Bool → Bool → Q → Prop}
    (no : Forbidden R) {h₁ v₀ : Q}
    (a : ∀ i, R i true h₁) (b : ∀ j, R false j v₀) :
    h₁ ≠ v₀ := by
  rintro rfl
  exact no _ false true (b false) (a true) (b true)

theorem otherPre {Q : Type} {R : Bool → Bool → Q → Prop}
    (no : Forbidden R) {h₁ h₀ : Q}
    (a : ∀ i, R i true h₁) (b : ∀ i, R i false h₀) :
    h₁ ≠ h₀ := by
  rintro rfl
  exact no _ false false (b false) (b true) (a false)

def p (s : Side) : Nat := if s then 1 else 2

def extra (s t : Side) : Nat := p s * (p t + 1) + (p s + 1) * p t

theorem leastGap (s t : Side) : 4 ≤ extra s t := by
  cases s <;> cases t <;> decide

theorem equalityNeedsHigh (s t : Side) : extra s t = 4 ↔ (s = true ∧ t = true) := by
  cases s <;> cases t <;> decide

theorem weighted (g : List Corner) :
    g.length * 4 ≤ (g.map (fun z => extra z.1 z.2)).sum := by
  induction g with
  | nil => simp
  | cons a g ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have t := leastGap a.1 a.2
    omega

/-- Each named pair has multiplicity 4×4 among independent charts. -/
theorem standardPrice (K : Nat) (g : List Corner) (cnt : g.length = 64)
    (bill : 256*2500 + 16*(g.map (fun z => extra z.1 z.2)).sum ≤ 256*K) :
    2516 ≤ K := by
  have h := weighted g
  omega

theorem pairPrice (K : Nat)
    (cases' : 51*50 ≤ K ∨ ∃ g : List Corner, g.length = 64 ∧
      256*2500 + 16*(g.map (fun z => extra z.1 z.2)).sum ≤ 256*K)
    (upper : K ≤ 2516) : K = 2516 := by
  rcases cases' with big | ⟨g,h,t⟩
  · omega
  have s := standardPrice K g h t
  omega

#print axioms WidthThree.gap
#print axioms WidthThree.transport
#print axioms WidthThree.threeWitnesses
#print axioms WidthThree.onePre
#print axioms WidthThree.otherPre
#print axioms WidthThree.pairPrice
end WidthThree
