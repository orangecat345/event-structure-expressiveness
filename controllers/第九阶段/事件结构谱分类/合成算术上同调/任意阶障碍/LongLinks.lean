import Std
namespace Spectrum.History.Counter
namespace Universal

/-- C_i = C_{i+1} is forced along a selected link. Stop at the first missing one.
    No assumptions on the number of links. -/
def Whole (k : Nat) (hit : Nat → Prop) := ∀ i, i < k → hit i
def Linked {D : Type} (k : Nat) (hit : Nat → Prop) (x : Nat → D) :=
  ∀ i, i < k → hit i → x i = x (i+1)

theorem chainEq {D : Type} {k : Nat} {hit : Nat → Prop} {x : Nat → D}
    (L : Linked k hit x) (all : Whole k hit) : x 0 = x k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun j hj => L j (by omega)) (fun j hj => all j (by omega))).trans
      (L n (by omega) (all n (by omega)))

theorem firstCut {k : Nat} {hit : Nat → Prop} (h : ¬ Whole k hit) :
    ∃ x : Nat → Bool, Linked k hit x ∧ x 0 ≠ x k := by
  obtain ⟨j,hj,m⟩ : ∃ j, j < k ∧ ¬ hit j := by
    apply Classical.byContradiction
    intro ha
    exact h (fun i hi => Classical.byContradiction fun q => ha ⟨i,hi,q⟩)
  refine ⟨fun i => decide (j < i),?_,by simp [hj]⟩
  intro i _ u
  have e : i ≠ j := fun r => m (r ▸ u)
  simp only [decide_eq_decide]
  omega

/-- Local equalities only. The x-classes belong to D, the three terminals
    have a separate code space. side means an independent demand a=b
    (B or a prefix of m). full is exhibition of the entire D block. -/
def LocalPlan (k : Nat) (hit : Nat → Prop) (pivot side full : Prop) :=
  ∃ (x : Nat → Bool) (a b c : Bool),
    Linked k hit x ∧ (full → ∀ i j, x i = x j) ∧
    (x 0 = x k → a = b) ∧ (side → a = b) ∧ (pivot → a = c) ∧ b ≠ c

theorem localPlanIff (k : Nat) (hit : Nat → Prop) (pivot side full : Prop) :
    LocalPlan k hit pivot side full ↔ ¬ (pivot ∧ (side ∨ full ∨ Whole k hit)) := by
  constructor
  · rintro ⟨x,a,b,c,l,d,m,s,p,n⟩ ⟨hp,h⟩
    apply n
    refine Eq.trans (b := a) ?_ (p hp)
    rcases h with h|h|h
    · exact (s h).symm
    · exact (m (d h 0 k)).symm
    · exact (m (chainEq l h)).symm
  · intro h
    by_cases hp : pivot
    · obtain ⟨x,L,n⟩ := firstCut (k:=k) (hit:=hit) (fun w => h ⟨hp,.inr (.inr w)⟩)
      exact ⟨x,true,false,true,L,fun f => False.elim (h ⟨hp,.inr (.inl f)⟩),
        fun e => False.elim (n e),fun s => False.elim (h ⟨hp,.inl s⟩),fun _ => rfl,by decide⟩
    · exact ⟨fun _ => false,false,false,true,fun _ _ _ => rfl,fun _ _ _ => rfl,
        fun _ => rfl,fun _ => rfl,fun p => False.elim (hp p),by decide⟩

variable {S C A : Type}

inductive Run (t : A → S → S → Prop) : List A → S → S → Prop
  | nil (x : S) : Run t [] x x
  | cons {w a x y z} : t a x y → Run t w y z → Run t (a::w) x z

theorem along {t : A → S → S → Prop} {r : S → S → Prop} {w : List A}
    (con : ∀ {a x y u v}, r x y → t a x u → t a y v → r u v)
    {x y u v : S} (e : r x y) (p : Run t w x u) (q : Run t w y v) : r u v := by
  induction p generalizing y with
  | nil => cases q; exact e
  | cons h _ ih =>
    cases q with
    | cons h' w' => exact ih (con e h h') w'

theorem bothOrders {t : A → S → S → Prop} {r : S → S → Prop} (trans : ∀ x y z, r x y → r y z → r x z)
    (con : ∀ {a x y u v}, r x y → t a x u → t a y v → r u v)
    {u v : List A} {x y p q a b c : S}
    (l : r x y) (k : r p q) (xp : Run t u x b) (yp : Run t u y a)
    (pp : Run t v p a) (qp : Run t v q c) : r b c :=
  trans b a c (along (r:=r) (t:=t) con l xp yp) (along (r:=r) (t:=t) con k pp qp)

end Universal
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Universal.chainEq
#print axioms Spectrum.History.Counter.Universal.firstCut
#print axioms Spectrum.History.Counter.Universal.localPlanIff
#print axioms Spectrum.History.Counter.Universal.along
#print axioms Spectrum.History.Counter.Universal.bothOrders
