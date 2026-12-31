import Std

namespace Mixed
variable {Q : Type}

def Away (sep : Q → Q → Prop) (v : Q) (L : List Q) : Prop :=
  ∀ i ∈ L, sep v i

def Strong (sep : Q → Q → Prop) (E D C : List Q) (v : Q) : Prop :=
  Away sep v E ∧ Away sep v D ∧ Away sep v C

-- x=da, t=db, f=dab=dba. All separations are in the ambient diagram.
theorem strong_or_two (E D C U : List Q) (a b : Q → Q) (sep : Q → Q → Prop)
    (irr : ∀ v, ¬sep v v)
    (x t f : Q) (ab : a t = f) (ba : b x = f)
    (xa : Away sep x D) (xc : Away sep x C)
    (te : Away sep t E) (tc : Away sep t C) (xt : sep x t)
    (hx : x ∈ E ∨ x ∈ U) (ht : t ∈ D ∨ t ∈ U)
    (fb : ∀ e ∈ E, Away sep (b e) E ∧ Away sep (b e) D ∧
        sep (b e) t ∧ (b e ∈ C ∨ b e ∈ U))
    (fa : ∀ d ∈ D, Away sep (a d) D ∧ Away sep (a d) C ∧
        (a d ∈ E ∨ a d ∈ U))
    (backA : ∀ d ∈ D, sep (a d) (a t) → sep t d)
    (backB : ∀ e ∈ E, sep (b e) (b x) → sep x e)
    (fixed : b x = x → Away sep x E) :
    Strong sep E D C x ∨ Strong sep E D C t ∨ Strong sep E D C f ∨
      (x ∈ U ∧ t ∈ U ∧ x ≠ t) ∨ (t ∈ U ∧ f ∈ U ∧ f ≠ t) ∨
      (x ∈ U ∧ f ∈ U ∧ f ≠ x) := by
  rcases hx with xe|xu
  · have hf := fb x xe
    rw [ba] at hf
    rcases ht with td|tu
    · have hg := fa t td
      rw [ab] at hg
      exact .inr (.inr (.inl ⟨hf.1,hf.2.1,hg.2.1⟩))
    · rcases hf.2.2.2 with fc|fu
      · right; left
        refine ⟨te,fun d dh => backA d dh ?_,tc⟩
        rw [ab]
        exact (fa d dh).2.1 f fc
      · have ne : f ≠ t := by
          intro eq
          exact irr t (eq ▸ hf.2.2.1)
        exact .inr (.inr (.inr (.inr (.inl ⟨tu,fu,ne⟩))))
  · rcases ht with td|tu
    · have hf := fa t td
      rw [ab] at hf
      rcases hf.2.2 with fe|fu
      · left
        refine ⟨fun e eh => backB e eh ?_,xa,xc⟩
        rw [ba]
        exact (fb e eh).1 f fe
      · by_cases eq : f = x
        · exact .inl ⟨fixed (ba.trans eq),xa,xc⟩
        · exact .inr (.inr (.inr (.inr (.inr ⟨xu,fu,eq⟩))))
    · have ne : x ≠ t := by
        intro eq
        exact irr t (eq ▸ xt)
      exact .inr (.inr (.inr (.inl ⟨xu,tu,ne⟩)))

theorem transfer (k w e p d q c s u r : Nat)
    (total : k=e+d+c+u) (outside : 2*p ≤ u+r) (cnt : r ≤ p)
    (join : 3*s+r ≤ w) (lifted : q ≤ s) :
    (e+p)+d+c ≤ k ∧ (e+2*p)+(d+q)+(c+2*s) ≤ k+w := by omega

theorem one (k w : Nat) (k4 : 4 ≤ k) (w3 : 3 ≤ w)
    (small : k ≤ 5 → 4 ≤ w) :
    8 ≤ k+w ∧ 12 ≤ k+2*w := by omega

theorem paired (k w : Nat) (k16 : 16 ≤ k) (w9 : 9 ≤ w)
    (e15 : w ≤ 15 → k ≥ 18) (e14 : w ≤ 14 → k ≥ 20)
    (e13 : w ≤ 13 → k ≥ 22) (e12 : w ≤ 12 → k ≥ 24)
    (e11 : w ≤ 11 → k ≥ 26) (e10 : w ≤ 10 → k ≥ 28)
    (e9 : w ≤ 9 → k ≥ 30) : 48 ≤ k+2*w := by omega

-- v is the product of the individual optimum costs in the background.
theorem next (a b k m v : Nat) (kind : m=2 ∨ m=3)
    (ha : v ≤ a) (hb : 2*v ≤ b) (step : b+(m-1)*a ≤ k) :
    (m+1)*v ≤ k := by rcases kind with h|h <;> subst m <;> omega

theorem next_sum (b c k m v : Nat) (kind : m=2 ∨ m=3)
    (hb : 2*v ≤ b) (hc : 3*v ≤ c) (step : 2*c+(m-2)*b ≤ k) :
    2*((m+1)*v) ≤ k := by rcases kind with h|h <;> subst m <;> omega

theorem repeated (i j k : Nat) (a : i=2 ∨ i=3) (b : j=2 ∨ j=3)
    (c : k=2 ∨ k=3) : i=j ∨ i=k ∨ j=k := by omega

#print axioms strong_or_two
#print axioms transfer
#print axioms one
#print axioms paired
#print axioms next
#print axioms next_sum
#print axioms repeated
end Mixed
