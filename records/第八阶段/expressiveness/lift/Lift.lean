import Std

namespace Lift
variable {Q V : Type}

-- A table has forced separation (opposite fresh answers) and arcs with
-- common labels. A pair of representations may identify different codes.
structure Table (Q : Type) where
  clash : Q → Q → Prop
  arc : Q → Nat → Q → Prop

structure Target (V : Type) where
  delta : Nat → V → V

def Legal (t : Table Q) (v : Target V) (f : Q → V) : Prop :=
  (∀ i j, t.clash i j → f i ≠ f j) ∧
  (∀ i j a, t.arc i a j → v.delta a (f i) = f j)

def Copies (t : Table Q) (v : Target V) (f g : Q → V) : Prop :=
  Legal t v f ∧ Legal t v g ∧
  (∀ i j, t.clash i j → f i ≠ g j ∧ g i ≠ f j)

def Apart (t : Table Q) (i j : Q) : Prop :=
  ∀ (V : Type) (v : Target V) (f g : Q → V), Copies t v f g → f i ≠ g j

theorem basic (t : Table Q) (i j : Q) (h : t.clash i j) : Apart t i j :=
  fun _ _ _ _ pair => (pair.2.2 i j h).1

theorem flip (t : Table Q) (i j : Q) (h : Apart t i j) : Apart t j i := by
  intro V v f g c
  have d : Copies t v g f := ⟨c.2.1,c.1,fun x y b => (c.2.2 x y b).symm⟩
  exact Ne.symm (h V v g f d)

theorem back (t : Table Q) (i j x y : Q) (l : Nat)
    (ix : t.arc i l x) (jy : t.arc j l y) (h : Apart t x y) : Apart t i j := by
  intro V v f g c eq
  apply h V v f g c
  rw [← c.1.2 i x l ix, ← c.2.1.2 j y l jy, eq]

-- Self-loops need the two-copy definition, not only one-step back propagation.
theorem fixed_point (t : Table Q) (x d h : Q) (l : Nat)
    (xx : t.arc x l x) (dh : t.arc d l h) (bad : t.clash d h) :
    Apart t x d := by
  intro V v f g c eq
  have z := c.1.2 x x l xx
  rw [eq, c.2.1.2 d h l dh] at z
  exact c.2.1.1 d h bad z.symm

-- Inclusion at two possibly different histories of an independent factor.
theorem transport {P : Type} (t : Table Q) (s : Table P)
    (a b : Q → P) (rename : Nat → Nat)
    (aa : ∀ i j, t.clash i j → s.clash (a i) (a j))
    (bb : ∀ i j, t.clash i j → s.clash (b i) (b j))
    (ab : ∀ i j, t.clash i j → s.clash (a i) (b j))
    (ba : ∀ i j, t.clash i j → s.clash (b i) (a j))
    (ua : ∀ i j u, t.arc i u j → s.arc (a i) (rename u) (a j))
    (ub : ∀ i j u, t.arc i u j → s.arc (b i) (rename u) (b j))
    (i j : Q) (sep : Apart t i j) : Apart s (a i) (b j) := by
  intro V v f g c
  let w : Target V := ⟨fun l => v.delta (rename l)⟩
  apply sep V w (f ∘ a) (g ∘ b)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun i j h => c.1.1 _ _ (aa i j h)
  · exact fun i j u h => c.1.2 _ _ _ (ua i j u h)
  · exact fun i j h => c.2.1.1 _ _ (bb i j h)
  · exact fun i j u h => c.2.1.2 _ _ _ (ub i j u h)
  · exact fun i j h => ⟨(c.2.2 _ _ (ab i j h)).1, (c.2.2 _ _ (ba i j h)).2⟩

variable [DecidableEq Q]

def Strong (E D : List Q) (sep : Q → Q → Prop) (x : Q) : Prop :=
  (∀ i ∈ E, sep x i) ∧ (∀ i ∈ D, sep x i)

theorem strong_or_two (E D U : List Q) (a b : Q → Q) (sep : Q → Q → Prop)
    (symm : ∀ i j, sep i j → sep j i)
    (hd : ∀ d ∈ D, ∀ t ∈ D, sep (a d) t)
    (hb : ∀ d ∈ D, ∀ e ∈ E, sep (a d) (b e))
    (x : Q)
    (backA : ∀ v, v = x ∨ v = b x → ∀ d ∈ D, sep (a v) (a d) → sep v d)
    (backB : ∀ e ∈ E, sep (b (a x)) (b e) → sep (a x) e)
    (fixed : a x = x → ∀ d ∈ D, sep x d)
    (xc : ∀ e ∈ E, sep x e)
    (zc : ∀ e ∈ E, sep (b x) e)
    (hx : x ∈ D ∨ x ∈ U) (hz : b x ∈ D ∨ b x ∈ U)
    (ht : a x ∈ E ∨ a x ∈ D ∨ a x ∈ U)
    (comm : a (b x) = b (a x)) :
    Strong E D sep x ∨ Strong E D sep (b x) ∨ Strong E D sep (a x) ∨
    (∃ v ∈ [x,b x], v ∈ U ∧ a x ∈ U ∧ v ≠ a x) := by
  rcases ht with te|td|tu
  · right; left
    refine ⟨zc, fun d dh => backA _ (.inr rfl) d dh ?_⟩
    rw [comm]
    exact symm _ _ (hb d dh _ te)
  · exact .inl ⟨xc, fun d dh => backA _ (.inl rfl) d dh (symm _ _ (hd d dh _ td))⟩
  rcases hx with xd|xu
  · rcases hz with zd|zu
    · right; right; left
      refine ⟨fun e eh => backB e eh ?_,hd _ xd⟩
      rw [← comm]
      exact hb _ zd e eh
    · by_cases eq : b x = a x
      · right; right; left
        exact ⟨by rw [← eq]; exact zc,hd _ xd⟩
      · exact .inr (.inr (.inr ⟨b x,by simp,zu,tu,eq⟩))
  · by_cases eq : a x = x
    · exact .inl ⟨xc, fixed eq⟩
    · exact .inr (.inr (.inr ⟨x,by simp,xu,tu,Ne.symm eq⟩))

theorem transfer (k w e p d q u r : Nat)
    (total : k=e+d+u) (outside : 2*p ≤ u+r) (join : 2*q+r ≤ w) :
    (e+2*p) + (d+2*q) ≤ k+w := by omega

theorem one (k w : Nat) (k3 : 3 ≤ k) (w2 : 2 ≤ w)
    (small : k ≤ 4 → 3 ≤ w) :
    6 ≤ k+w ∧ 9 ≤ k+2*w := by omega

theorem paired (k w : Nat) (k9 : 9 ≤ k) (w4 : 4 ≤ w)
    (e8 : w ≤ 8 → k ≥ 11) (e7 : w ≤ 7 → k ≥ 13)
    (e6 : w ≤ 6 → k ≥ 15) (e5 : w ≤ 5 → k ≥ 17)
    (e4 : w ≤ 4 → k ≥ 19) : 27 ≤ k+2*w := by omega

theorem step (k e u d p h t : Nat)
    (total : k=e+d+u) (outside : p ≤ u) (prev : h ≤ e+p) (other : t ≤ d) :
    h+t ≤ k := by omega

theorem four (cost sum : Nat → Nat)
    (one : 3 ≤ cost 1) (oneSum : 6 ≤ sum 1)
    (twoSum : 18 ≤ sum 2) (threeSum : 54 ≤ sum 3)
    (grow : ∀ i, sum i + cost i ≤ cost (i+1)) :
    81 ≤ cost 4 := by
  have g1 : sum 1 + cost 1 ≤ cost 2 := grow 1
  have g2 : sum 2 + cost 2 ≤ cost 3 := grow 2
  have g3 : sum 3 + cost 3 ≤ cost 4 := grow 3
  omega

#print axioms basic
#print axioms flip
#print axioms back
#print axioms fixed_point
#print axioms transport
#print axioms strong_or_two
#print axioms transfer
#print axioms one
#print axioms paired
#print axioms step
#print axioms four
end Lift
