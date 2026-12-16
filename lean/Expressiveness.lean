import Std

/- All observations retain occurrence identities. Streams below are chronological. -/
namespace Expressiveness

variable {H S O E : Type}

def Factors (valid : H → Prop) (state : H → S) (obs : H → O) : Prop :=
  ∃ read : S → O, ∀ h, valid h → read (state h) = obs h

/-- Same observable answer on each reachable fibre is necessary and sufficient. -/
theorem observation_factor [Nonempty O] (valid : H → Prop) (state : H → S) (obs : H → O) :
    Factors valid state obs ↔
    ∀ h k, valid h → valid k → state h = state k → obs h = obs k := by
  classical
  constructor
  · rintro ⟨read, hr⟩ h k vh vk eq
    rw [← hr h vh, ← hr k vk, eq]
  · intro agree
    let P := fun s => ∃ h, valid h ∧ state h = s
    refine ⟨fun s => if t : P s then obs (Classical.choose t) else Classical.ofNonempty, ?_⟩
    intro h ok
    have p : P (state h) := ⟨h, ok, rfl⟩
    simp only [dite_eq_left p]
    exact agree _ _ (Classical.choose_spec p).1 ok (Classical.choose_spec p).2

abbrev Lang (E : Type) := List E → Prop
def past (h : List E) : E → Prop := fun e => e ∈ h
def Closed (L : Lang E) := ∀ h w, L (h ++ w) → L h
def Fresh (L : Lang E) := ∀ h e, L (h ++ [e]) → e ∉ h
def NextOnly (L : Lang E) :=
  ∀ h k, L h → L k → past h = past k → ∀ e, L (h ++ [e]) ↔ L (k ++ [e])
def FutureOnly (L : Lang E) :=
  ∀ h k, L h → L k → past h = past k → ∀ w, L (h ++ w) ↔ L (k ++ w)

theorem next_iff_future (L : Lang E) (closed : Closed L) :
    NextOnly L ↔ FutureOnly L := by
  constructor
  · intro step h k vh vk eq w
    induction w generalizing h k with
    | nil => simpa using (iff_of_true vh vk)
    | cons a w ih =>
      have p := step h k vh vk eq a
      have q : past (h ++ [a]) = past (k ++ [a]) := by
        funext b
        have b' : (b ∈ h) = (b ∈ k) := congrFun eq b
        simp [past, b']
      rw [show h ++ a :: w = (h ++ [a]) ++ w by simp,
          show k ++ a :: w = (k ++ [a]) ++ w by simp]
      constructor
      · intro x
        have y := closed _ _ x
        exact (ih _ _ y (p.mp y) q).mp x
      · intro x
        have y := closed _ _ x
        exact (ih _ _ (p.mpr y) y q).mpr x
  · exact fun all h k vh vk eq e => all h k vh vk eq [e]

/-- One conflict-free CDES entry for each target. All contexts are present.
    A false row requires the target itself, impossible at its first occurrence. -/
abbrev Table (E : Type) := E → (E → Prop) → E → Prop
def Enabled (T : Table E) (C : E → Prop) (e : E) :=
  ¬ C e ∧ ∀ x, T e C x → C x

def Runs (T : Table E) (h : List E) : Prop :=
  ∀ u e v, h = u ++ e :: v → Enabled T (past u) e

theorem runs_step (T : Table E) (h : List E) (e : E) :
    Runs T (h ++ [e]) ↔ Runs T h ∧ Enabled T (past h) e := by
  constructor
  · intro r
    exact ⟨fun u a v huv => r u a (v ++ [e]) (by simp [huv]), r h e [] rfl⟩
  · rintro ⟨r,en⟩ u a v eq
    cases hv : v.reverse with
    | nil =>
      have empty : v = [] := by simpa using congrArg List.reverse hv
      subst v
      have p : e = a ∧ h = u := by
        have hrev := congrArg List.reverse eq
        simp at hrev
        exact ⟨hrev.1, by simpa using congrArg List.reverse hrev.2⟩
      rw [← p.1, ← p.2]
      exact en
    | cons b w =>
      have v' : v = w.reverse ++ [b] := by simpa using congrArg List.reverse hv
      have q : h = u ++ a :: w.reverse := by
        rw [v'] at eq
        have t : h ++ [e] = (u ++ a :: w.reverse) ++ [b] := by simpa using eq
        have rev := congrArg List.reverse t
        simp only [List.reverse_append, List.reverse_singleton, List.cons_append,
          List.nil_append, List.cons.injEq] at rev
        simpa using congrArg List.reverse rev.2
      exact r _ _ _ q

/-- Exact criterion for the full-context fragment on finite event types.
    On infinite types this theorem concerns abstract tables, without finiteness. -/
theorem context_realization (L : Lang E) (root : L []) (closed : Closed L)
    (fresh : Fresh L) : (∃ T : Table E, ∀ h, L h ↔ Runs T h) ↔ FutureOnly L := by
  rw [← next_iff_future L closed]
  constructor
  · rintro ⟨T,rep⟩ h k vh vk eq e
    rw [rep, rep, runs_step, runs_step, eq]
    simp [(rep h).mp vh, (rep k).mp vk]
  · intro next
    let yes := fun (e : E) C => ∃ h, L h ∧ past h = C ∧ L (h ++ [e])
    let T : Table E := fun e C x => x = e ∧ ¬ yes e C
    have step : ∀ h, L h → ∀ e, L (h ++ [e]) ↔ Enabled T (past h) e := by
      intro h vh e
      constructor
      · intro ok
        exact ⟨fresh h e ok, fun x hx => False.elim (hx.2 ⟨h,vh,rfl,ok⟩)⟩
      · intro en
        have a : yes e (past h) := by
          apply Classical.byContradiction; intro bad
          exact en.1 (en.2 e ⟨rfl,bad⟩)
        obtain ⟨k,vk,eq,ok⟩ := a
        exact (next k h vk vh eq e).mp ok
    refine ⟨T, ?_⟩
    have inductionRev : ∀ u : List E, L u.reverse ↔ Runs T u.reverse := by
      intro u
      induction u with
      | nil =>
        exact iff_of_true root (by intro a e v eq; simp at eq)
      | cons e u ih =>
        rw [List.reverse_cons, runs_step]
        constructor
        · intro h
          have a := closed _ _ h
          exact ⟨ih.mp a,(step _ a _).mp h⟩
        · rintro ⟨a,b⟩
          exact (step _ (ih.mpr a) _).mpr b
    intro h
    simpa using inductionRev h.reverse

end Expressiveness


namespace Expressiveness
variable {E S : Type}

/-- Domains are finite words. none is stop, some e takes the next token.
    Law normalization / finite support are supplied at the application boundary. -/
def branch (p z : List E → Rat) (h : List E) : Option E → Rat
  | none => z h
  | some a => p (h ++ [a])

def row (p z : List E → Rat) (h : List E) (o : Option E) : Rat :=
  branch p z h o / p h

def Generates (p z : List E → Rat) (s : List E → S) (K : S → Option E → Rat) :=
  ∀ h o, branch p z h o = K (s h) o * p h

/-- Main quantitative theorem. p is prefix mass, z is stop mass.
    A zero-mass prefix has only zero-mass children. -/
theorem kernel_realization (p z : List E → Rat) (s : List E → S)
    (support : ∀ h, p h = 0 → ∀ o, branch p z h o = 0) :
    (∃ K, Generates p z s K) ↔
    ∀ h k, p h ≠ 0 → p k ≠ 0 → s h = s k → row p z h = row p z k := by
  rw [← observation_factor (fun h => p h ≠ 0) s (row p z)]
  constructor
  · rintro ⟨K,g⟩
    refine ⟨K, ?_⟩
    intro h ok
    funext o
    exact (show branch p z h o / p h = K (s h) o by
      rw [g h o, Rat.mul_div_cancel ok]).symm
  · rintro ⟨K,g⟩
    refine ⟨K, ?_⟩
    intro h o
    by_cases ok : p h = 0
    · rw [support h ok, ok, Rat.mul_zero]
    · rw [g h ok]
      exact (Rat.div_mul_cancel ok).symm

/-- Recursively applying the kernel recovers every prefix mass. -/
def replay (s : List E → S) (K : S → Option E → Rat) (w : List E) :=
  (w.foldl (fun (a : List E × Rat) e =>
    (a.1 ++ [e], K (s a.1) (some e) * a.2)) ([],1))

theorem replay_exact (p z : List E → Rat) (s : List E → S) (K : S → Option E → Rat)
    (g : Generates p z s K) (one : p [] = 1) (w : List E) :
    replay s K w = (w,p w) ∧ z w = K (s w) none * p w := by
  refine ⟨?_, g w none⟩
  suffices H : ∀ u : List E, replay s K u.reverse = (u.reverse,p u.reverse) by
    simpa using H w.reverse
  intro u
  induction u with
  | nil => simp [replay,one]
  | cons e u ih =>
    rw [List.reverse_cons]
    unfold replay at ih ⊢
    rw [List.foldl_append,ih]
    have h : p (u.reverse ++ [e]) = _ := g u.reverse (some e)
    simp [h]

theorem timeout_separation (r : S → Rat) (s t : S)
    (a : r s = 4/5) (b : r t = 1/2) : s ≠ t := by
  intro eq
  rw [eq,b] at a
  exact (by decide +kernel : (1/2 : Rat) ≠ 4/5) a

/-- A diagonal acceptance table cannot share a state at two different cuts.
    reach may be nondeterministic. -/
theorem diagonal_cut {I : Type} (reach : I → S → Prop) (test : S → I → Prop)
    (spec : ∀ i j, (∃ s, reach i s ∧ test s j) ↔ i = j) :
    ∃ encode : I → S, Function.Injective encode := by
  classical
  have wit (i : I) := (spec i i).mpr rfl
  refine ⟨fun i => Classical.choose (wit i), ?_⟩
  intro i j eq
  refine (spec i j).mp ⟨_,(Classical.choose_spec (wit i)).1,?_⟩
  change Classical.choose (wit i) = Classical.choose (wit j) at eq
  rw [eq]
  exact (Classical.choose_spec (wit j)).2

theorem deadline_cut {I : Type} (time : I → Rat) (inj : Function.Injective time)
    (reach : I → S → Prop) (test : S → Rat → Prop)
    (spec : ∀ i j, (∃ s, reach i s ∧ test s (1-time j)) ↔ time i + (1-time j) = 1) :
    ∃ encode : I → S, Function.Injective encode := by
  apply diagonal_cut reach (fun s j => test s (1-time j))
  intro i j
  rw [spec]
  have hi : time j + (1-time j) = 1 := by rw [Rat.add_comm,Rat.sub_add_cancel]
  constructor
  · intro h
    apply inj
    apply Rat.add_left_cancel (1-time j)
    rw [Rat.add_comm, h, Rat.add_comm, hi]
  · rintro rfl
    exact hi

/-- Singleton-step version of the add/drop edge in Arbach et al., Fig. 9.
    a adds c -> t, d drops it. There is no other initial requirement. -/
inductive Act where | a | d | c | t deriving DecidableEq, Repr
open Act
def modified (edge : Bool) : Act → Bool
  | a => true
  | d => false
  | _ => edge

def dynamicFrom (seen : List Act) (edge : Bool) : List Act → Bool
  | [] => true
  | e :: w => !seen.contains e && (e != t || !edge || seen.contains c) &&
      dynamicFrom (e :: seen) (modified edge e) w

abbrev dynamic : Lang Act := fun w => dynamicFrom [] false w = true

theorem add_drop_split : ¬ NextOnly dynamic := by
  intro summary
  have eq : past [a,d] = past [d,a] := by
    funext x
    simp [past, or_comm]
  have bad := (summary [a,d] [d,a] (by decide) (by decide) eq t).mp (by decide)
  exact (by decide : ¬ dynamic ([d,a] ++ [t])) bad

theorem no_context_for_add_drop : ¬ ∃ T : Table Act, ∀ h, dynamic h ↔ Runs T h := by
  rintro ⟨T,rep⟩
  apply add_drop_split
  intro h k vh vk eq e
  rw [rep, rep, runs_step, runs_step, eq]
  simp [(rep h).mp vh, (rep k).mp vk]

end Expressiveness
