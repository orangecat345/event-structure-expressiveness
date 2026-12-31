import Std
/-!
A path-count formula for the smallest advance-message alphabet with
individual deadlines. The observer sees nested prefixes, not a deadline
chosen by an oracle. Finite traces, independent of any particular dataset.
-/
namespace PrefixBudget
variable {X V Y M : Type}
def Coherent (seen : Nat → X → V) (due : X → Nat) (answer : X → Y)
    (msg : X → M) : Prop :=
  ∀ x z, seen (due x) x = seen (due x) z → msg x = msg z → answer x = answer z

def Decoder (seen : Nat → X → V) (due : X → Nat) (answer : X → Y)
    (msg : X → M) : Prop :=
  ∃ f : Nat → V → M → Option Y,
    (∀ x, f (due x) (seen (due x) x) (msg x) = some (answer x)) ∧
    ∀ x t y, f t (seen t x) (msg x) = some y → answer x = y

theorem decode_iff (seen : Nat → X → V) (due : X → Nat) (answer : X → Y)
    (msg : X → M) : Decoder seen due answer msg ↔ Coherent seen due answer msg := by
  constructor
  · rintro ⟨f,ok,sound⟩ x z e m
    exact (sound z (due x) (answer x) (by rw [← e,← m,ok])).symm
  · intro ok
    classical
    let avail := fun t v m x => due x = t ∧ seen t x = v ∧ msg x = m
    let f : Nat → V → M → Option Y := fun t v m =>
      if h : ∃ x, avail t v m x then some (answer h.choose) else none
    have sound : ∀ x t y, f t (seen t x) (msg x) = some y → answer x = y := by
      intro x t y r
      dsimp [f] at r
      split at r
      · next h =>
          obtain ⟨a,b,c⟩ := h.choose_spec
          exact (ok h.choose x (by rw [a]; exact b) c).symm.trans (Option.some.inj r)
      · contradiction
    refine ⟨f,?_,sound⟩
    intro x
    have h : ∃ u, avail (due x) (seen (due x) x) (msg x) u := ⟨x,rfl,rfl,rfl⟩
    dsimp [f]
    rw [dite_eq_left h]
    obtain ⟨a,b,c⟩ := h.choose_spec
    exact congrArg some (ok h.choose x (by rw [a]; exact b) c)

def Nested (seen : Nat → X → V) : Prop :=
  ∀ {t u x z}, t ≤ u → seen u x = seen u z → seen t x = seen t z
def OnPath (seen : Nat → X → V) (due : X → Nat) (path x : X) : Prop :=
  seen (due x) x = seen (due x) path
def Bounded (seen : Nat → X → V) (due : X → Nat) (answer : X → Y) (k : Nat) : Prop :=
  ∀ path (ys : List Y), ys.Nodup →
    (∀ y ∈ ys, ∃ x, OnPath seen due path x ∧ answer x = y) → ys.length ≤ k

theorem same_path {seen : Nat → X → V} (nest : Nested seen)
    {due : X → Nat} {answer : X → Y} {msg : X → M}
    (ok : Coherent seen due answer msg) {path x z : X}
    (a : OnPath seen due path x) (b : OnPath seen due path z) (m : msg x = msg z) :
    answer x = answer z := by
  rcases Nat.le_total (due x) (due z) with h|h
  · exact ok x z (a.trans (nest h b).symm) m
  · exact (ok z x (b.trans (nest h a).symm) m.symm).symm

theorem necessary {seen : Nat → X → V} (nest : Nested seen)
    {due : X → Nat} {answer : X → Y} {k : Nat} {msg : X → Fin k}
    (ok : Coherent seen due answer msg) : Bounded seen due answer k := by
  classical
  intro path ys uniq covered
  let owned (m : Fin k) (x : X) := OnPath seen due path x ∧ msg x = m
  let f (m : Fin k) : Option Y :=
    if h : ∃ x, owned m x then some (answer h.choose) else none
  have part : ys.map some ⊆ (List.finRange k).map f := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
    obtain ⟨x,hx,rfl⟩ := covered y hy
    refine List.mem_map.mpr ⟨msg x,List.mem_finRange _,?_⟩
    have h : ∃ z, owned (msg x) z := ⟨x,hx,rfl⟩
    dsimp [f]
    rw [dite_eq_left h]
    exact congrArg some (same_path (seen := seen) (due := due) (msg := msg) nest ok h.choose_spec.1 hx h.choose_spec.2)
  have uq : (ys.map some).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (Option.some.inj e)) uniq
  simpa using uq.length_le_of_subset part

section Book
variable [DecidableEq Y]
def extend (a : List Y) : List Y → List Y
  | [] => a
  | y::ys => extend (if y ∈ a then a else a ++ [y]) ys

theorem head_kept (a : List Y) (y : Y) : a <+: (if y ∈ a then a else a ++ [y]) := by
  split
  · exact ⟨[],by simp⟩
  · exact List.prefix_append _ _

theorem extend_kept (a b : List Y) : a <+: extend a b := by
  induction b generalizing a with
  | nil => exact ⟨[],by simp [extend]⟩
  | cons y ys ih => exact (head_kept a y).trans (ih _)

theorem extend_mem {a b : List Y} {z : Y} : z ∈ extend a b ↔ z ∈ a ∨ z ∈ b := by
  induction b generalizing a with
  | nil => simp [extend]
  | cons y ys ih =>
    rw [extend,ih]
    split
    · next e =>
      simp only [List.mem_cons]
      constructor
      · intro h
        exact h.imp_right Or.inr
      · rintro (h|rfl|h)
        · exact Or.inl h
        · exact Or.inl e
        · exact Or.inr h
    · simp [or_assoc]

theorem extend_nodup (a b : List Y) (h : a.Nodup) : (extend a b).Nodup := by
  induction b generalizing a with
  | nil => exact h
  | cons y ys ih =>
    rw [extend]
    apply ih
    split
    · exact h
    · next e =>
      rw [List.nodup_append]
      refine ⟨h,by simp,?_⟩
      intro v ha w hb hw
      simp only [List.mem_singleton] at hb
      exact e (hw.trans hb ▸ ha)

variable [DecidableEq V] (xs : List X) (seen : Nat → X → V) (due : X → Nat) (answer : X → Y)
def added (x : X) (t : Nat) : List Y :=
  (xs.filter fun z => decide (due z = t ∧ seen t z = seen t x)).map answer

def book (x : X) : Nat → List Y
  | 0 => []
  | t+1 => extend (book x t) (added xs seen due answer x t)

theorem own (all : ∀ x, x ∈ xs) (x : X) :
    answer x ∈ book xs seen due answer x (due x+1) := by
  rw [book,extend_mem]
  exact Or.inr (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨all _,by simp⟩,rfl⟩)

theorem short (x : X) (t k : Nat) (cap : Bounded seen due answer k) :
    (book xs seen due answer x t).length ≤ k := by
  apply cap x
  · induction t with
    | zero => simp [book]
    | succ t ih => exact extend_nodup _ _ ih
  · induction t with
    | zero => simp [book]
    | succ t ih =>
      intro y hy
      rw [book,extend_mem] at hy
      rcases hy with h|h
      · exact ih _ h
      obtain ⟨z,hz,e⟩ := List.mem_map.mp h
      obtain ⟨r,w⟩ := of_decide_eq_true (List.mem_filter.mp hz).2
      exact ⟨z,by unfold OnPath; rw [r]; exact w,e⟩

theorem agree (nest : Nested seen) (x z : X) (t : Nat)
    (same : seen t x = seen t z) :
    book xs seen due answer x (t+1) = book xs seen due answer z (t+1) := by
  induction t with
  | zero => simp [book,added,same]
  | succ t ih =>
    have prev := ih (nest (Nat.le_succ t) same)
    change extend (book xs seen due answer x (t+1)) (added xs seen due answer x (t+1)) =
      extend (book xs seen due answer z (t+1)) (added xs seen due answer z (t+1))
    simp only [prev,added,same]

theorem grows (x : X) {t u : Nat} (le : t ≤ u) :
    book xs seen due answer x t <+: book xs seen due answer x u := by
  induction le with
  | refl => exact ⟨[],by simp⟩
  | step h ih => exact ih.trans (extend_kept _ _)

theorem book_codes {a b : List Y} {x y : Y} (h : a <+: b)
    (hx : x ∈ a) (hy : y ∈ b) (e : a.idxOf x = b.idxOf y) : x = y := by
  obtain ⟨c,rfl⟩ := h
  have x' : x ∈ a ++ c := List.mem_append_left _ hx
  have he : (a++c).idxOf x = (a++c).idxOf y := by
    rw [List.idxOf_append, ite_eq_left hx]
    exact e
  have f : (a++c)[(a++c).idxOf x]? = some x := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr x'),List.getElem_idxOf]
  have g : (a++c)[(a++c).idxOf y]? = some y := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hy),List.getElem_idxOf]
  rw [he,g] at f
  exact Option.some.inj f.symm

theorem possible (all : ∀ x, x ∈ xs) (nest : Nested seen)
    (k : Nat) (cap : Bounded seen due answer k) :
    ∃ msg : X → Fin k, Coherent seen due answer msg := by
  let m := fun x => book xs seen due answer x (due x+1)
  have mem : ∀ x, answer x ∈ m x := own xs seen due answer all
  let code : X → Fin k := fun x => ⟨(m x).idxOf (answer x),
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (mem x))
      (short xs seen due answer _ _ k cap)⟩
  refine ⟨code,?_⟩
  intro x z same equal
  have e : (m x).idxOf (answer x) = (m z).idxOf (answer z) := congrArg Fin.val equal
  rcases Nat.le_total (due x) (due z) with h|h
  · apply book_codes _ (mem x) (mem z) e
    unfold m
    rw [agree xs seen due answer nest x z _ same]
    exact grows xs seen due answer _ (Nat.succ_le_succ h)
  · apply Eq.symm
    apply book_codes _ (mem z) (mem x) e.symm
    unfold m
    rw [agree xs seen due answer nest x z _ same]
    exact grows xs seen due answer _ (Nat.succ_le_succ h)
end Book

theorem path_formula (xs : List X) (all : ∀ x, x ∈ xs)
    (seen : Nat → X → V) (nest : Nested seen) (due : X → Nat) (answer : X → Y) (k : Nat) :
    (∃ msg : X → Fin k, Decoder seen due answer msg) ↔ Bounded seen due answer k := by
  classical
  constructor
  · rintro ⟨msg,h⟩
    exact necessary (seen := seen) (msg := msg) nest ((decode_iff seen due answer msg).mp h)
  · intro h
    obtain ⟨msg,ok⟩ := possible xs seen due answer all nest k h
    exact ⟨msg,(decode_iff _ _ _ _).mpr ok⟩

#print axioms decode_iff
#print axioms same_path
#print axioms necessary
#print axioms possible
#print axioms path_formula
end PrefixBudget
