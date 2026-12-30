import Std
namespace Spectrum.History.Counter
namespace Tight
variable {X L M I : Type}

/-- q meets two different fibres of P. -/
def Bridge (P : X → L) (Q : X → M) (q : M) :=
  ∃ x y, Q x = q ∧ Q y = q ∧ P x ≠ P y
def Inside (P : X → L) (Q : X → M) (p : L) (q : M) :=
  ∀ x, P x = p → Q x = q

theorem bridgeNotInside (P : X → L) (Q : X → M) (q : M) (h : Bridge P Q q) :
    ∀ p, ¬ Inside Q P q p := by
  obtain ⟨x,y,hx,hy,d⟩ := h
  intro p f
  exact d ((f x hx).trans (f y hy).symm)

theorem nonBridgeInside (P : X → L) (Q : X → M) (x : X) (h : ¬ Bridge P Q (Q x)) :
    Inside Q P (Q x) (P x) := by
  intro y t
  exact Classical.byContradiction (fun e => h ⟨y,x,t,rfl,e⟩)

theorem strictInBridge (P : X → L) (Q : X → M) (p : L) (q : M)
    (surj : ∃ x, P x = p) (subset : Inside P Q p q) (strict : ¬ Inside Q P q p) :
    Bridge P Q q := by
  obtain ⟨x,hx⟩ := surj
  apply Classical.byContradiction
  intro h
  have kk := nonBridgeInside P Q x
  rw [subset x hx,hx] at kk
  exact strict (kk h)

theorem disjointMergers (P : X → L) (Q : X → M) (p : L) (q r : M)
    (surj : ∃ x, P x = p) (a : Inside P Q p q) (b : Inside P Q p r) : q = r := by
  obtain ⟨x,hx⟩ := surj
  exact (a x hx).symm.trans (b x hx)

theorem mustMerge {r n₀ n₁ n₂ kept : Nat}
    (countP : kept + n₁ + 2*n₂ = 52)
    (countH : kept + n₀ + n₁ + n₂ = r) (small : r ≤ 51) :
    1 ≤ n₂ ∧ n₀ < n₂ := by omega

theorem noUnusedBridge {r n₀ n₁ kept : Nat}
    (countP : kept + n₁ + 2 = 52) (countH : kept + n₀ + n₁ + 1 = r)
    (small : r ≤ 51) : n₀ = 0 ∧ r = 51 := by omega

/-- The target chart is fixed first. A common named input has compatible
    representatives in some one source chart, even if Q depends on names. -/
def Charts (Q : X → M) (pt : I → L → X) (a b : L) :=
  ∀ i, Q (pt i a) = Q (pt i b)

theorem forwardCharts {Q : X → M} {pt : I → L → X} {a b c d : L}
    (h : Charts Q pt a b)
    (lift : ∀ j, ∃ i, Q (pt i a) = Q (pt i b) → Q (pt j c) = Q (pt j d)) :
    Charts Q pt c d := by
  intro j
  obtain ⟨i,v⟩ := lift j
  exact v (h i)

theorem acrossCharts {Q : X → M} {pt : I → L → X} {a b c : L}
    (h : Charts Q pt a b) (g : Charts Q pt b c) : Charts Q pt a c :=
  fun i => (h i).trans (g i)

/-- A forced bridge has to consume a whole label. If exactly one label
    can be consumed in each chart, then the chartwise class is global. -/
theorem commonAnchor {Q : X → M} {P : X → L} {a b : X} {p : L}
    (all : ∀ q, Bridge P Q q → ∃ t, Inside P Q t q)
    (one : ∀ t, Inside P Q t (Q a) → t = p)
    (hb : P b = p) (g : Bridge P Q (Q a)) : Q b = Q a := by
  obtain ⟨t,h⟩ := all (Q a) g
  exact h b (hb.trans (one t h).symm)

end Tight
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Tight.bridgeNotInside
#print axioms Spectrum.History.Counter.Tight.nonBridgeInside
#print axioms Spectrum.History.Counter.Tight.strictInBridge
#print axioms Spectrum.History.Counter.Tight.disjointMergers
#print axioms Spectrum.History.Counter.Tight.mustMerge
#print axioms Spectrum.History.Counter.Tight.noUnusedBridge
#print axioms Spectrum.History.Counter.Tight.forwardCharts
#print axioms Spectrum.History.Counter.Tight.acrossCharts
#print axioms Spectrum.History.Counter.Tight.commonAnchor
