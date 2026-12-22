import Std

namespace Residual
variable {Q E S : Type}

-- A controller observing the same flags and code accepts the same continuations.
def run (step : S → Q → E → Option (S × Q)) : S → Q → List E → Bool
  | _, _, [] => true
  | s, q, e :: es =>
      match step s q e with
      | none => false
      | some (s',q') => run step s' q' es

theorem future {H : Type} (step : S → Q → E → Option (S × Q))
    (flags : H → S) (code : H → Q) (allowed : H → List E → Bool)
    (correct : ∀ x w, allowed x w = run step (flags x) (code x) w)
    {x y : H} (f : flags x = flags y) (c : code x = code y) :
    allowed x = allowed y := by
  funext w
  rw [correct, correct, f, c]

theorem recover {H T P : Type} (step : S → Q → E → Option (S × Q))
    (flags : H → S) (code : H → Q) (allowed : H → List E → Bool)
    (correct : ∀ x w, allowed x w = run step (flags x) (code x) w)
    (tag : H → T) (cls : H → P)
    (see : ∀ x y, tag x = tag y → flags x = flags y)
    (sep : ∀ x y, tag x = tag y → allowed x = allowed y → cls x = cls y)
    {x y : H} (t : tag x = tag y) (c : code x = code y) :
    cls x = cls y :=
  sep x y t (future step flags code allowed correct (see x y t) c)

-- Two occurrences of a write key can use the same token. The forbidden
-- relation is checked across starts, not just from a fixed root.
theorem key {T H I U : Type}
    (value : I → H → Q) (view : H → U) (token : H → T)
    (bad : H → H → Prop)
    (force : ∀ x y, bad x y → ∀ i j, value i x ≠ value j y)
    (same : ∀ x y, view x = view y → ¬bad x y → token x = token y)
    {x y : H} {i j : I} (v : view x = view y)
    (c : value i x = value j y) : token x = token y :=
  same x y v (fun b => force x y b i j c)

-- Blind example W. P, P' and D lie outside three disjoint palettes each.
-- The counting hypotheses are direct inclusions, valid even with extra roots.
theorem five (k K : Nat) (R P P' D C S₁ S₂ H V : List Q) (a b c : Q → Q)
    (p : R.length + 2*k + P.length ≤ K)
    (p' : R.length + 2*k + P'.length ≤ K)
    (d : R.length + 2*k + D.length ≤ K)
    (kr : k ≤ R.length) (ch : C.length ≤ R.length)
    (part : S₁.length + S₂.length = C.length)
    (kh : k ≤ H.length) (kv : k ≤ V.length) (nh : H.Nodup) (nv : V.Nodup)
    (hitH : H ⊆ D ++ S₂.map a)
    (hitV : V ⊆ P ++ P.map c ++ D.map b ++ P'.map b ++ S₁.map b) :
    16*k + 4*(R.length-k) ≤ 5*K := by
  have h := nh.length_le_of_subset hitH
  have v := nv.length_le_of_subset hitV
  simp only [List.length_append, List.length_map] at h v
  omega

theorem split_cover
    (R A B X U C H V K : Q → Prop) (a b c : Q → Q)
    (inK : ∀ x, (V x ∨ B x ∨ C x ∨ H x) → K x)
    (sep : ∀ x, (B x → ¬R x ∧ ¬X x) ∧
               (A x → ¬X x) ∧ (U x → ¬R x ∧ ¬A x ∧ ¬C x ∧ ¬H x))
    (f : ∀ x, (R x → B (b x)) ∧ (A x → U (c x)) ∧
              (B x → ¬R (a x) ∧ ¬A (a x)))
    (back : ∀ x, (V x → (∃ y, C y ∧ b y = x) ∧ (∃ z, B z ∧ c z = x)) ∧
                 (H x → ∃ y, C y ∧ a y = x)) :
    let P := fun x => K x ∧ ¬R x ∧ ¬A x ∧ ¬X x
    let P' := fun x => K x ∧ ¬R x ∧ ¬B x ∧ ¬X x
    let D := fun x => K x ∧ ¬R x ∧ ¬A x ∧ ¬U x
    (∀ x, H x → D x ∨ ∃ y, C y ∧ ¬B y ∧ a y = x) ∧
    (∀ x, V x → P x ∨ (∃ y, P y ∧ c y = x) ∨
            ∃ y, (D y ∨ P' y ∨ (C y ∧ B y)) ∧ b y = x) := by
  dsimp
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (back x).2 hx
    by_cases hb : B y
    · have u := (f y).2.2 hb
      exact Or.inl ⟨inK _ (by grind),u.1,u.2,fun h => ((sep _).2.2 h).2.2.2 hx⟩
    · exact Or.inr ⟨y,hy,hb,rfl⟩
  · intro x hx
    obtain ⟨⟨y,hy,he⟩,⟨z,hz,hf⟩⟩ := (back x).1 hx
    by_cases u : U x
    · by_cases hr : R y
      · have h := (f y).1 hr
        rw [he] at h
        exact Or.inl ⟨inK _ (by grind),((sep _).1 h).1,((sep _).2.2 u).2.1,((sep _).1 h).2⟩
      · refine Or.inr (Or.inr ⟨y,?_,he⟩)
        by_cases hb : B y
        · exact Or.inr (Or.inr ⟨hy,hb⟩)
        by_cases ha : A y
        · exact Or.inr (Or.inl ⟨inK _ (by grind),hr,hb,(sep _).2.1 ha⟩)
        exact Or.inl ⟨inK _ (by grind),hr,ha,fun h => ((sep _).2.2 h).2.2.1 hy⟩
    · have ns : ¬A z := by
        intro H'
        rw [← hf] at u
        exact u ((f z).2.1 H')
      exact Or.inr (Or.inl ⟨z,⟨inK _ (by grind),((sep _).1 hz).1,ns,((sep _).1 hz).2⟩,hf⟩)

#print axioms future
#print axioms recover
#print axioms key
#print axioms five
#print axioms split_cover
end Residual
