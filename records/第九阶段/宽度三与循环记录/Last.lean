import Std
/-!
A ledger for the last branch of K₃(3), and local facts used at equality.
All averages are cleared by a *common* positive integer multiplier d.
The hypotheses of these inequalities are derived in the accompanying proof.
-/
namespace TripleWidth

def Single {α : Type} (P : α → Prop) : Prop :=
  ∃ a, P a ∧ ∀ b, P b → b = a

private theorem twoOfNotSingle {α : Type} (P : α → Prop)
    (e : ∃ a, P a) (ns : ¬Single P) :
    ∃ a b, P a ∧ P b ∧ a ≠ b := by
  classical
  obtain ⟨a,h⟩ := e
  by_cases r : ∃ b, P b ∧ a ≠ b
  · obtain ⟨b,t,k⟩ := r
    exact ⟨a,b,h,t,k⟩
  · exact False.elim (ns ⟨a,h,fun b hb => by
      apply Classical.byContradiction
      intro k
      exact r ⟨b,hb,Ne.symm k⟩⟩)

/-- If two faces meet, their sets of full witnesses are nonempty,
disjoint subsets of the same fibre of width at most three. -/
theorem singletonAtCrossing {α : Type} (P Q : α → Prop)
    (p : ∃ a, P a) (q : ∃ b, Q b)
    (apart : ∀ a, P a → Q a → False)
    (slot : α → Fin 3)
    (inj : ∀ a b, P a ∨ Q a → P b ∨ Q b → slot a = slot b → a = b) :
    Single P ∨ Single Q := by
  classical
  by_cases a : Single P
  · exact Or.inl a
  by_cases b : Single Q
  · exact Or.inr b
  obtain ⟨w,x,hw,hx,wx⟩ := twoOfNotSingle P p a
  obtain ⟨y,z,hy,hz,yz⟩ := twoOfNotSingle Q q b
  have swx : slot w ≠ slot x := fun e => wx (inj _ _ (.inl hw) (.inl hx) e)
  have syz : slot y ≠ slot z := fun e => yz (inj _ _ (.inr hy) (.inr hz) e)
  have neq : ∀ i j, P i → Q j → slot i ≠ slot j := by
    intro i j hi hj he
    have h := inj _ _ (.inl hi) (.inr hj) he
    exact apart j (h ▸ hi) hj
  have swy := neq _ _ hw hy
  have swz := neq _ _ hw hz
  have sxy := neq _ _ hx hy
  have sxz := neq _ _ hx hz
  omega

/-- Formal form of the last contradiction. Source i has two simultaneous
requirements. The same deterministic image must witness the whole face and
the selected partner. A singleton full witness excludes the opposite side. -/
theorem twoPromisedPartners {α β : Type} (P : β → Prop)
    (src : Bool → α → Prop) (partner : Bool → β → Prop)
    (step : Bool → α → β)
    (can : ∀ i, ∃ s, src i s)
    (whole : ∀ i s, src i s → P (step i s))
    (mate : ∀ i s, src i s → partner i (step i s))
    (apart : ∀ s, partner false s → partner true s → False) : ¬Single P := by
  rintro ⟨b,_,unique⟩
  obtain ⟨l,hl⟩ := can false
  obtain ⟨r,hr⟩ := can true
  have u := mate false l hl
  have v := mate true r hr
  rw [unique _ (whole _ _ hl)] at u
  rw [unique _ (whole _ _ hr)] at v
  exact apart b u v

/-- A saturated double fork has only three slots. If it uses three
different labels, there is no further slot with a fourth label. -/
theorem fullThree (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ t : Fin 3, t = a ∨ t = b ∨ t = c := by
  intro t
  omega

theorem twoDirected (M L₀ L₁ : Nat)
    (base : 52*2500 + L₀ + L₁ ≤ M)
    (a : 936 ≤ 2*L₀) (b : 936 ≤ 2*L₁) :
    130936 ≤ M := by omega

theorem otherLarge (M : Nat)
    (pay : 38*2516+14*2500+7*(2550-2516) ≤ M) :
    130846 ≤ M := by omega

structure Bill (M d : Nat) where
  positive : 0 < d
  extra : Nat
  slack : Nat
  irregular : Nat
  unsaturated : Nat
  reduced : Nat
  paid : 124800*d+52*(116*d+extra+slack) ≤ M*d+2*reduced
  losses : reduced ≤ 16*slack+9*irregular+7*unsaturated
  corners : 3*irregular ≤ 5*extra
  strong : 4*unsaturated ≤ extra+slack

theorem balance {M d : Nat} (b : Bill M d) :
    130832*d+2*b.extra+66*b.unsaturated ≤ M*d ∧
    130832*d+20*b.slack+22*b.extra ≤ M*d+14*b.unsaturated := by
  have h := b.paid
  have t := b.losses
  have g := b.corners
  have r := b.strong
  omega

theorem price {M d : Nat} (b : Bill M d) : 130832 ≤ M := by
  have t := (balance b).1
  apply Nat.le_of_mul_le_mul_right _ b.positive
  omega

theorem rigid {M d : Nat} (b : Bill M d) (small : M ≤ 130832) :
    M = 130832 ∧ b.extra = 0 ∧ b.slack = 0 ∧ b.unsaturated = 0 ∧
      b.irregular = 0 ∧ b.reduced = 0 := by
  have u := price b
  have l := Nat.mul_le_mul_right d small
  have v := balance b
  have a := b.corners
  have c := b.losses
  omega

/-- Semantic reductions into these branches are external. -/
theorem finalPrice {M : Nat}
    (split : 130833 ≤ M ∨ 130846 ≤ M ∨ 130936 ≤ M ∨
      53*2500 ≤ M ∨ ∃ d, Nonempty (Bill M d))
    (construction : M ≤ 52*2516) : M = 130832 := by
  rcases split with x|x|x|x|⟨d,⟨b⟩⟩
  · omega
  · omega
  · omega
  · omega
  · exact (rigid b (by omega)).1

#print axioms TripleWidth.singletonAtCrossing
#print axioms TripleWidth.twoPromisedPartners
#print axioms TripleWidth.fullThree
#print axioms TripleWidth.twoDirected
#print axioms TripleWidth.otherLarge
#print axioms TripleWidth.balance
#print axioms TripleWidth.price
#print axioms TripleWidth.rigid
#print axioms TripleWidth.finalPrice
end TripleWidth
