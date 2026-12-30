import Std
namespace Spectrum.History.Counter
namespace Third

/-- Counting hypotheses for a chart with 48 points in each of three packings.
    m counts all maximal faces, e counts those not isolated, t counts the
    single-tagged ones among these, and d counts repeated tagged points. -/
structure Packs (m e t d : Nat) : Prop where
  min : 48 ≤ m
  budget : e + t + d + 144 ≤ 3 * m
  zero : t = 0 → e ≤ 2 * d
  one : t = 1 → e + 48 ≤ 1 + m + 2 * d
  two : t = 2 → e + 48 ≤ 2 + m + 2 * d ∨ e + 96 ≤ 2 * m + 2 * d

theorem at51 {e t d : Nat} (h : Packs 51 e t d) : e ≤ 6 := by
  obtain ⟨_,a,b,c,f⟩ := h
  by_cases k : t = 0
  · specialize b k
    omega
  by_cases l : t = 1
  · specialize c l
    omega
  have g : t = 2 ∨ e ≤ 6 := by omega
  rcases g with u|u
  · specialize f u
    omega
  · exact u

theorem at52 {e t d : Nat} (h : Packs 52 e t d) : e ≤ 9 := by
  obtain ⟨_,a,b,c,f⟩ := h
  by_cases k : t = 0
  · specialize b k
    omega
  by_cases l : t = 1
  · specialize c l
    omega
  have g : t = 2 ∨ e ≤ 9 := by omega
  rcases g with u|u
  · specialize f u
    omega
  · exact u

theorem pairNoFork {m e t d n : Nat} (h : Packs m e t d) (k : 52 ≤ m)
    (bill : 52 * (m - e) + 50 * e ≤ n) : 2686 ≤ n := by
  by_cases u : m = 52
  · subst m
    have := at52 h
    omega
  have := h.budget
  omega

theorem largeChart {m e t d n : Nat} (h : Packs m e t d) (k : 53 ≤ m)
    (bill : 2578 * (m - e) + 2500 * e ≤ n) : 135464 ≤ n := by
  have := h.budget
  omega

theorem twoRestricted {e t d n : Nat} (h : Packs 52 e t d)
    (bill : 2595 * (52 - e) + 2500 * e ≤ n) : 134085 ≤ n := by
  have := at52 h
  omega

theorem markedPlane {r n : Nat} (h : 2686 ≤ r) (cost : 50 * r ≤ n) :
    134300 ≤ n := by omega

/- Passing from a relation to maximal faces preserves uniform witnesses. -/
variable {A B T : Type}
def Represents (R : A → B → T → Prop) (H : A → Prop) (b : B) (t : T) :=
  ∀ a, H a → R a b t
def Face (R : A → B → T → Prop) (H : A → Prop) :=
  ∃ b t, Represents R H b t
def MaxFace (R : A → B → T → Prop) (H : A → Prop) :=
  Face R H ∧ ∀ K, Face R K → (∀ a, H a → K a) → ∀ a, K a → H a
def Narrow (R : A → B → T → Prop) :=
  ∀ a b u v w, R a b u → R a b v → R a b w → u = v ∨ u = w ∨ v = w

theorem uniqueMax {R : A → B → T → Prop} {H K : A → Prop} {b : B} {t : T}
    (m : MaxFace R H) (n : MaxFace R K)
    (h : Represents R H b t) (k : Represents R K b t) : H = K := by
  have u : Face R (fun a => H a ∨ K a) := by
    exact ⟨b,t,fun a p => p.elim (h a) (k a)⟩
  exact funext fun a => propext ⟨fun v => n.2 _ u (fun _ => Or.inr) a (.inl v),
    fun v => m.2 _ u (fun _ => Or.inl) a (.inr v)⟩

theorem maxNarrow {R : A → B → T → Prop} (w : Narrow R) (b : B)
    (shift : ∀ H, Face R H → ∃ t, Represents R H b t)
    (a : A) (H K L : A → Prop) (m : MaxFace R H) (n : MaxFace R K) (p : MaxFace R L)
    (h : H a) (k : K a) (l : L a) : H = K ∨ H = L ∨ K = L := by
  obtain ⟨u,hu⟩ := shift H m.1
  obtain ⟨v,hv⟩ := shift K n.1
  obtain ⟨z,hz⟩ := shift L p.1
  rcases w a b u v z (hu a h) (hv a k) (hz a l) with rfl|rfl|rfl
  · exact .inl (uniqueMax m n hu hv)
  · exact .inr (.inl (uniqueMax m p hu hz))
  · exact .inr (.inr (uniqueMax n p hv hz))

theorem maxClosure {R : A → B → T → Prop}
    (extend : ∀ H, Face R H → ∃ K, MaxFace R K ∧ ∀ a, H a → K a)
    (step : A → A → Prop)
    (move : ∀ b t, ∃ u, ∀ a v, R a b t → step a v → R v b u)
    {H : A → Prop} (m : MaxFace R H) :
    ∃ K, MaxFace R K ∧ ∀ a v, H a → step a v → K v := by
  obtain ⟨b,t,h⟩ := m.1
  obtain ⟨u,g⟩ := move b t
  let J := fun v => ∃ a, H a ∧ step a v
  have j : Face R J := by
    refine ⟨b,u,?_⟩
    intro v hv
    obtain ⟨a,ha,d⟩ := hv
    exact g a v (h a ha) d
  obtain ⟨K,mK,k⟩ := extend J j
  exact ⟨K,mK,fun a v ha d => k v ⟨a,ha,d⟩⟩

end Third
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Third.at51
#print axioms Spectrum.History.Counter.Third.at52
#print axioms Spectrum.History.Counter.Third.pairNoFork
#print axioms Spectrum.History.Counter.Third.largeChart
#print axioms Spectrum.History.Counter.Third.twoRestricted
#print axioms Spectrum.History.Counter.Third.markedPlane
#print axioms Spectrum.History.Counter.Third.uniqueMax
#print axioms Spectrum.History.Counter.Third.maxNarrow
#print axioms Spectrum.History.Counter.Third.maxClosure
