import Expressiveness

namespace Expressiveness
variable {E : Type}

/-- Stable bundles and directed disabling. In block e f, a prior f blocks e. -/
structure EB (E : Type) where
  block : E → E → Prop
  bundle : (E → Prop) → E → Prop
  irrefl : ∀ e, ¬ block e e
  stable : ∀ X e, bundle X e → ∀ a b, X a → X b → a ≠ b → block a b

def permits (B : EB E) (C : E → Prop) (e : E) : Prop :=
  (¬ C e) ∧ (∀ f, B.block e f → ¬ C f) ∧
  ∀ X, B.bundle X e → ∃ a, X a ∧ C a

def language (B : EB E) : Lang E :=
  fun h => ∀ u e v, h = u ++ e :: v → permits B (past u) e

def Includes (L : Lang E) (B : EB E) : Prop := ∀ h, L h → language B h

/-- Union of all constraints valid in some upper model, on a fixed alphabet. -/
def hull (L : Lang E) : EB E where
  block e f := ∃ B, Includes L B ∧ B.block e f
  bundle X e := ∃ B, Includes L B ∧ B.bundle X e
  irrefl e := by
    rintro ⟨B,_,b⟩
    exact B.irrefl e b
  stable X e := by
    rintro ⟨B,ok,b⟩ a c ax cx ne
    exact ⟨B,ok,B.stable X e b a c ax cx ne⟩

theorem hull_contains (L : Lang E) (fresh : Fresh L) (closed : Closed L) :
    Includes L (hull L) := by
  intro h valid u e v eq
  subst h
  have p : L ((u ++ [e]) ++ v) := by simpa using valid
  refine ⟨fresh u e (closed _ _ p), ?_, ?_⟩
  · rintro f ⟨B,ok,b⟩
    exact (ok _ valid u e v rfl).2.1 f b
  · rintro X ⟨B,ok,b⟩
    exact (ok _ valid u e v rfl).2.2 X b

theorem hull_minimal (L : Lang E) (B : EB E) (ok : Includes L B) :
    Includes (language (hull L)) B := by
  intro h valid u e v eq
  have p := valid u e v eq
  exact ⟨p.1, fun f b => p.2.1 f ⟨B,ok,b⟩, fun X b => p.2.2 X ⟨B,ok,b⟩⟩

theorem eb_exact (L : Lang E) (fresh : Fresh L) (closed : Closed L) :
    (∃ B, language B = L) ↔ language (hull L) = L := by
  constructor
  · rintro ⟨B,eq⟩
    have ok : Includes L B := fun h a => by rw [eq]; exact a
    funext h
    apply propext
    exact ⟨fun a => eq ▸ (hull_minimal L B ok h a), hull_contains L fresh closed h⟩
  · exact fun eq => ⟨_,eq⟩

theorem hull_monotone (L M : Lang E) (sub : ∀ h, L h → M h)
    (fresh : Fresh M) (closed : Closed M) :
    Includes (language (hull L)) (hull M) :=
  hull_minimal _ _ (fun h p => hull_contains M fresh closed h (sub h p))

/-- Three-way obstruction, independent of the spelling of the three events.
    Singleton runs eliminate prerequisite bundles. Pair runs eliminate blockers. -/
theorem forced_triple (B : EB E) (a b c : E)
    (ab : language B [a,b]) (ac : language B [a,c])
    (bc : language B [b,c]) (alone : language B [c]) :
    language B [a,b,c] := by
  have wa := ab [] a [b] rfl
  have wb := ab [a] b [] rfl
  have wc := alone [] c [] rfl
  have l := ac [a] c [] rfl
  have r := bc [b] c [] rfl
  have endC : permits B (past [a,b]) c := by
    constructor
    · simp only [past, List.mem_cons, List.not_mem_nil, or_false] at *
      rintro (h|h)
      · exact l.1 (by simp [past,h])
      · exact r.1 (by simp [past,h])
    constructor
    · intro f bf
      simp only [past,List.mem_cons,List.not_mem_nil,or_false]
      rintro (h|h)
      · exact l.2.1 f bf (by simp [past,h])
      · exact r.2.1 f bf (by simp [past,h])
    · intro X bx
      obtain ⟨i,_,hi⟩ := wc.2.2 X bx
      simp [past] at hi
  intro u e v eq
  match u with
  | [] => simp at eq; rw [← eq.1]; exact wa
  | [_] => simp at eq; rcases eq with ⟨rfl,rfl,_⟩; exact wb
  | [_,_] => simp at eq; rcases eq with ⟨rfl,rfl,rfl,_⟩; exact endC
  | _::_::_::_ => simp at eq

end Expressiveness
