import Std

namespace Translation

abbrev Language (E : Type) := List E → Prop

def project {E : Type} (alphabet : E → Bool) (w : List E) :=
  w.filter alphabet

def projected {E : Type} (L : Language E) (A : E → Bool) : Language E :=
  fun u => ∃ v, L v ∧ project A v = u

def sync {E I : Type} (A : I → E → Bool) (P : I → Language E) : Language E :=
  fun w => ∀ i, P i (project (A i) w)

-- Canonical projection synthesis is complete for every given family of alphabets.
theorem canonical {E I : Type} (L : Language E) (A : I → E → Bool) :
    (∃ P, ∀ w, L w ↔ sync A P w) ↔
    (∀ w, L w ↔ sync A (fun i => projected L (A i)) w) := by
  constructor
  · rintro ⟨P,h⟩ w
    constructor
    · intro hw i
      exact ⟨w,hw,rfl⟩
    · intro hw
      apply (h w).mpr
      intro i
      obtain ⟨v,hv,eq⟩ := hw i
      rw [← eq]
      exact (h v).mp hv i
  · intro h
    exact ⟨_,h⟩

-- Only one-step extensions of legal words have to be tested.
theorem boundary {E : Type} (L T : Language E) (root : L [])
    (closed : ∀ w e, T (w ++ [e]) → T w) :
    (∀ w, T w → L w) ↔
    (∀ w e, L w → ¬ L (w ++ [e]) → ¬ T (w ++ [e])) := by
  constructor
  · intro h w e _ bad ht
    exact bad (h _ ht)
  · intro h w
    suffices ∀ u : List E, T u.reverse → L u.reverse by simpa using this w.reverse
    intro u
    induction u with
    | nil => exact fun _ => root
    | cons e v ih =>
      rw [List.reverse_cons]
      intro ht
      exact Classical.byContradiction fun bad => h v.reverse e (ih (closed v.reverse e ht)) bad ht

-- Disjointness of participant sets is exactly non-coverage of a pair.
theorem separation {E I : Type} (A : I → E → Bool) (a b : E) :
    (¬ ∃ i, A i a = true ∧ A i b = true) ↔
    (∀ i, A i a = true → A i b = false) := by
  constructor
  · intro h i ha
    cases hb : A i b
    · rfl
    · exact False.elim (h ⟨i,ha,hb⟩)
  · rintro h ⟨i,ha,hb⟩
    rw [h i ha] at hb
    contradiction

-- Guards and updates are constrained only by equality of their input views.
def compatible {Q E H : Type} (z : H → Q) (fresh allow : H → E → Prop)
    (next : H → E → H) (G U : H → H → E → Prop) : Prop :=
  ∀ h k e, z h = z k → fresh h e → fresh k e →
    (G h k e → (allow h e ↔ allow k e)) ∧
    (U h k e → allow h e → allow k e → z (next h e) = z (next k e))

theorem transfer {Q E H : Type} (z : H → Q) (fresh allow : H → E → Prop)
    (next : H → E → H) (G U G' U' : H → H → E → Prop)
    (guard : ∀ h k e, fresh h e → fresh k e → (G h k e ↔ G' h k e))
    (update : ∀ h k e, allow h e → allow k e → (U h k e ↔ U' h k e)) :
    compatible z fresh allow next G U ↔ compatible z fresh allow next G' U' := by
  constructor
  · intro f h k e same fh fk
    obtain ⟨g,u⟩ := f h k e same fh fk
    exact ⟨fun r => g ((guard h k e fh fk).mpr r),
           fun r a b => u ((update h k e a b).mpr r) a b⟩
  · intro f h k e same fh fk
    obtain ⟨g,u⟩ := f h k e same fh fk
    exact ⟨fun r => g ((guard h k e fh fk).mp r),
           fun r a b => u ((update h k e a b).mp r) a b⟩

-- Z, anchors are root=0, b=1, d=2. Variables x,t,y denote da, db, dc.
theorem forced (x t y : Fin 3) (a b : Fin 3 → Fin 3)
    (ax : a 2 = x) (bt : b 2 = t) (b0 : b 0 = 1)
    (xD : x ≠ 2) (xC : x ≠ y) (tE : t ≠ 0) (tB : t ≠ 1)
    (yE : y ≠ 0) (yD : y ≠ 2) :
    b x = 1 ∧ a t = 0 := by
  have hy : y = 1 := by omega
  have hx : x = 0 := by omega
  have ht : t = 2 := by omega
  rw [hx,ht,b0,ax,hx]
  simp

-- A merged endpoint lies in one of three small sets.
def imageOf {Q : Type} (f : Q → Q) (P : Q → Prop) (y : Q) :=
  ∃ x, P x ∧ f x = y

theorem charge {Q : Type} (E B D C A T : Q → Prop)
    (a b : Q → Q) (be : ∀ x, E x → B (b x)) (ad : ∀ x, D x → A (a x))
    (ac : ∀ x, A x → ¬ C x)
    (x t : Q) (hx : A x) (ht : T t) (square : b x = a t) :
    (B (b x) ∧ ¬ C (b x)) ∨ imageOf b (fun v => A v ∧ ¬ E v) (b x) ∨
    imageOf a (fun v => T v ∧ ¬ D v) (b x) := by
  by_cases ex : E x
  · by_cases dt : D t
    · have h : A (b x) := square.symm ▸ ad _ dt
      exact Or.inl ⟨be x ex,ac _ h⟩
    · exact Or.inr (Or.inr ⟨t,⟨ht,dt⟩,square.symm⟩)
  · exact Or.inr (Or.inl ⟨x,⟨hx,ex⟩,rfl⟩)

-- Both B minus C and T minus D lie outside the E,C,D anchors.
theorem outside {Q : Type} (E B D C T : Q → Prop)
    (be : ∀ x, B x → ¬ E x) (bd : ∀ x, B x → ¬ D x)
    (te : ∀ x, T x → ¬ E x) (tc : ∀ x, T x → ¬ C x)
    (tb : ∀ x, T x → ¬ B x) (x : Q) :
    (((B x ∧ ¬ C x) ∨ (T x ∧ ¬ D x)) → ¬ (E x ∨ C x ∨ D x)) ∧
    ¬ ((B x ∧ ¬ C x) ∧ (T x ∧ ¬ D x)) := by
  constructor
  · rintro (⟨b,nc⟩|⟨t,nd⟩) (e|c|d)
    · exact be x b e
    · exact nc c
    · exact bd x b d
    · exact te x t e
    · exact tc x t c
    · exact nd d
  · exact fun h => tb x h.2.1 h.1.1

theorem amplification (M K F p q r : Nat)
    (h : M ≤ F) (cover : F ≤ p+q+r)
    (hpr : 3*M+p+r ≤ K) (hq : 3*M+q ≤ K) :
    7*M ≤ 2*K := by omega

#print axioms canonical
#print axioms boundary
#print axioms separation
#print axioms transfer
#print axioms forced
#print axioms charge
#print axioms outside
#print axioms amplification

end Translation
