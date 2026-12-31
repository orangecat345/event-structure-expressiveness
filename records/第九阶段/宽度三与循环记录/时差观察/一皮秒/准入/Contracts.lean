import Std

/-!
Two finite pulse paths, a conjunction of two retained markers, and one
inertial output gate. These are the rules of the mathematical model, not a
semantics for all Verilog primitives. Times are integers. A transition
which matures at the exact time of cancellation survives.
-/
namespace Admission

abbrev Wave := List (Int × Int)

/-- A high segment [l,h) before the gate. The rise and fall, if not cancelled,
    would take effect at u and v. -/
structure Part where
  l : Int
  h : Int
  u : Int
  v : Int
  deriving Repr

def single (x : Part) : Wave := if x.u ≤ x.h then [(x.u,x.v)] else []

def serial (x y : Part) : Wave :=
  if x.h < x.u then single y
  else if x.v ≤ y.l then (x.u,x.v) :: single y
  else [(x.u,y.v)]

def first (x y : Part) : Int :=
  if x.l < y.l then x.u else if y.l < x.l then y.u else min x.u y.u
def last (x y : Part) : Int :=
  if x.h < y.h then y.v else if y.h < x.h then x.v else min x.v y.v

/-- Touching or overlapping high segments are one input to the gate.
    The later arriving cancellation request can also join disjoint inputs. -/
def fire (x y : Part) : Wave :=
  if x.h < y.l then serial x y
  else if y.h < x.l then serial y x
  else single ⟨min x.l y.l,max x.h y.h,first x y,last x y⟩

def step (x y : Part) (ex ey : Prop) [Decidable ex] [Decidable ey] : Wave :=
  if ex then (if ey then fire x y else single x)
  else (if ey then single y else [])

/-- Two wires labelled by order of arrival. They have the same falling
    path delay d in the profiles below. k and m are the later and earlier
    marker delays; w abbreviates the larger of the two path cutoffs.
    o is the gate arc used when a marker creates the rising transition. -/
structure Paths where
  a : Int
  s : Int
  d : Int
  m : Int
  k : Int
  r : Int
  u : Int
  o : Int
  f : Int
  g : Int
  w : Int
  H : Int
  deriving Repr

variable (p : Paths)

/-- The later pulse is based at zero, the earlier one at -j. -/
def mark (j : Int) := max (p.m-j) p.k
def left (j x : Int) : Part :=
  let z := mark p j
  ⟨max (p.a-j) z,x+p.d-j,
    if z ≤ p.a-j then p.a-j+p.r else z+p.o,x+p.d-j+p.f⟩
def right (j y : Int) : Part :=
  let z := mark p j
  ⟨max p.s z,y+p.d,
    if z ≤ p.s then p.s+p.u else z+p.o,y+p.d+p.g⟩

def run (j x y : Int) : Wave :=
  let a := left p j x
  let b := right p j y
  step a b (p.w ≤ x ∧ a.l < a.h) (p.w ≤ y ∧ b.l < b.h)

def t₀ := min (p.a+p.r) (p.s+p.u)
def base := t₀ p + p.H - p.d - min p.f p.g
def gap := p.d - p.s + p.f
def whenOn (j : Int) :=
  min (if p.k ≤ p.a-j then p.a-j+p.r else p.k+p.o) (p.s+p.u)
def earliest (J : Int) :=
  min (max (p.k+p.r) (p.a+p.r-J)) (p.s+p.u)

/-- Explicit sufficient conditions on the hardware profile for the closed
    forms. They will be checked, not assumed, for all 16 instantiations. -/
structure Fit : Prop where
  live : 0 < p.r ∧ 0 < p.u ∧ 0 < p.f ∧ 0 < p.g ∧ 0 < p.H
  marks : p.m ≤ p.a ∧ p.m ≤ p.s ∧ p.k ≤ p.a ∧ p.k < p.s
  slew : p.r ≤ p.u + 1 ∧ p.u ≤ p.r + 1
  clip : p.r ≤ p.o ∧ p.k+p.o ≤ p.a+p.r ∧ p.k+p.o+p.f ≤ p.s
  barrier : 0 ≤ gap p
  enough : p.w ≤ base p-1 ∧ 0 < p.w ∧
    p.a + p.r ≤ base p-1+p.d ∧ p.s+p.u ≤ base p-1+p.d

theorem left_times (q : Fit p) (j x : Int) :
    left p j x = ⟨max (p.a-j) p.k,x+p.d-j,
    if p.k ≤ p.a-j then p.a-j+p.r else p.k+p.o,x+p.d-j+p.f⟩ := by
  have h := q.marks
  simp only [left]
  congr 1
  · unfold mark; omega
  · by_cases a : p.k ≤ p.a-j
    · have b : mark p j ≤ p.a-j := by unfold mark; omega
      rw [ite_eq_left b, ite_eq_left a]
    · have b : ¬ mark p j ≤ p.a-j := by unfold mark; omega
      rw [ite_eq_right b, ite_eq_right a]
      unfold mark; omega

theorem right_times (q : Fit p) {j : Int} (hj : 0 ≤ j) (y : Int) :
    right p j y = ⟨p.s,y+p.d,p.s+p.u,y+p.d+p.g⟩ := by
  have h := q.marks
  have r : mark p j ≤ p.s := by unfold mark; omega
  have z : max p.s (mark p j) = p.s := by omega
  simp [right,r,z]

theorem start_eq (q : Fit p) {j : Int} (hj : 0 ≤ j) (x y : Int) :
    first (left p j x) (right p j y) = whenOn p j := by
  have h := q.marks
  have a := q.slew
  have b := q.clip
  have c := q.live
  rw [left_times p q, right_times p q hj]
  unfold first whenOn
  dsimp only
  by_cases h1 : p.k ≤ p.a-j
  · simp only [ite_eq_left h1]
    split
    · omega
    · split <;> omega
  · have h2 : max (p.a-j) p.k < p.s := by omega
    simp only [ite_eq_right h1,ite_eq_left h2]
    omega

theorem early_le (q : Fit p) {j : Int} (hj : 0 ≤ j) :
    whenOn p j ≤ t₀ p := by
  have h := q.clip
  unfold whenOn t₀
  split <;> omega

theorem when_floor (q : Fit p) {j J : Int} (_hj : 0 ≤ j) (hJ : j ≤ J) :
    earliest p J ≤ whenOn p j := by
  have h := q.clip
  unfold earliest whenOn
  split <;> omega

theorem at_floor (q : Fit p) {J : Int} (hJ : 0 ≤ J) :
    let j := min J (p.a-p.k)
    0 ≤ j ∧ j ≤ J ∧ whenOn p j = earliest p J := by
  have h := q.marks
  dsimp only [earliest,whenOn]
  split <;> omega


structure Live (x : Part) : Prop where
  first : x.l < x.u
  ready : x.u ≤ x.h
  endLater : x.h < x.v

theorem one_step (a b : Part) (ha : Live a) (hb : Live b) (h : a.l < b.h)
    (s : b.l < a.v) : fire a b = [(first a b,last a b)] := by
  obtain ⟨d,e,f⟩ := ha
  obtain ⟨g,j,k⟩ := hb
  by_cases r : a.h < b.l
  · have r₁ : a.l < b.l := by omega
    have r₂ : a.h < b.h := by omega
    simp [fire,serial,r,show ¬ a.h < a.u by omega,show ¬ a.v ≤ b.l by omega,first,last,r₁,r₂]
  · have w : first a b ≤ max a.h b.h := by
      unfold first
      split
      · omega
      · split <;> omega
    simp [fire,single,r,show ¬ b.h < a.l by omega,w]

theorem two_step (a b : Part) (ha : Live a) (hb : Live b)
    (s : a.v ≤ b.l) : fire a b = [(a.u,a.v),(b.u,b.v)] := by
  obtain ⟨d,e,f⟩ := ha
  obtain ⟨g,j,k⟩ := hb
  simp [fire,serial,single,show a.h < b.l by omega,show ¬ a.h < a.u by omega,s,j]

theorem present (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : base p-1 ≤ x) (hy : base p-1 ≤ y) (cut : j ≤ x + gap p) :
    Live (left p j x) ∧ Live (right p j y) ∧ (left p j x).l < (right p j y).h := by
  have a := q.enough
  have b := q.clip
  have c := q.live
  have d := q.marks
  unfold gap at cut
  rw [left_times p q, right_times p q hj]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> dsimp only
  · split <;> omega
  · split <;> omega
  all_goals omega

theorem ready_run (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : base p-1 ≤ x) (hy : base p-1 ≤ y) (cut : j ≤ x + gap p) :
    run p j x y = fire (left p j x) (right p j y) := by
  obtain ⟨⟨a,b,_⟩,⟨e,f,_⟩,_⟩ := present p q hj hx hy cut
  have z := q.enough
  have h1 : p.w ≤ x ∧ (left p j x).l < (left p j x).h := by omega
  have h2 : p.w ≤ y ∧ (right p j y).l < (right p j y).h := by omega
  simp [run,step,h1,h2]

def stopAt (j x y : Int) := last (left p j x) (right p j y)

theorem steady (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : base p-1 ≤ x) (hy : base p-1 ≤ y) (cut : j < x + gap p) :
    run p j x y = [(whenOn p j,stopAt p j x y)] := by
  obtain ⟨a,b,c⟩ := present p q hj hx hy (Int.le_of_lt cut)
  have d : (right p j y).l < (left p j x).v := by
    rw [left_times p q, right_times p q hj]
    dsimp only
    unfold gap at cut
    omega
  rw [ready_run p q hj hx hy (Int.le_of_lt cut),one_step _ _ a b c d,start_eq p q hj]
  rfl

theorem split_at_edge (q : Fit p) {x y : Int}
    (hx : base p-1 ≤ x) (hy : base p-1 ≤ y) :
    (run p (x+gap p) x y).length = 2 := by
  have a := q.enough
  have b := q.barrier
  have hj : 0 ≤ x+gap p := by omega
  obtain ⟨r,s,_⟩ := present p q hj hx hy (Int.le_refl _)
  have t : (left p (x+gap p) x).v ≤ (right p (x+gap p) y).l := by
    rw [left_times p q, right_times p q hj]
    unfold gap
    dsimp only
    omega
  rw [ready_run p q hj hx hy (Int.le_refl _),two_step _ _ r s t]
  rfl

theorem end_bound (q : Fit p) {j x y P : Int} (hj : 0 ≤ j) (hy : P ≤ y) :
    P+p.d+min p.f p.g ≤ stopAt p j x y := by
  unfold stopAt
  rw [left_times p q, right_times p q hj]
  dsimp only [last]
  split
  · omega
  · split <;> omega

theorem first_short (q : Fit p) :
    run p 0 (base p-1) (base p-1) = [(t₀ p,t₀ p+p.H-1)] := by
  have h := q.enough
  have c := q.barrier
  have eq : whenOn p 0 = t₀ p := by
    have r := q.marks
    have z : p.k ≤ p.a := by omega
    simp [whenOn,t₀,z]
  rw [steady p q (Int.le_refl _) (Int.le_refl _) (Int.le_refl _) (by omega),eq]
  unfold stopAt
  rw [left_times p q,right_times p q (Int.le_refl _)]
  simp [last]
  unfold base
  omega

/-- A stable word needs one full high interval. -/
def one (H : Int) (w : Wave) : Prop :=
  ∃ a b, w = [(a,b)] ∧ a+H ≤ b

theorem one_iff (H a b : Int) : one H [(a,b)] ↔ a+H ≤ b := by
  constructor
  · rintro ⟨x,y,e,h⟩
    simp only [List.cons.injEq,Prod.mk.injEq] at e
    omega
  · intro h; exact ⟨a,b,rfl,h⟩

/-- Quantify separately over every width, not just equal widths. -/
def safe (P J : Int) : Prop :=
  ∀ j x y : Int, 0 ≤ j → j ≤ J → P ≤ x → P ≤ y → one p.H (run p j x y)

theorem safe_iff (q : Fit p) {P J : Int} (hJ : 0 ≤ J) :
    safe p P J ↔ base p ≤ P ∧ J < P + gap p := by
  constructor
  · intro h
    have hp : base p ≤ P := by
      apply Classical.byContradiction
      intro n
      have bad := h 0 (base p-1) (base p-1) (Int.le_refl _) hJ (by omega) (by omega)
      rw [first_short p q,one_iff] at bad
      omega
    refine ⟨hp,?_⟩
    apply Classical.byContradiction
    intro n
    have a := q.enough
    have b := q.barrier
    have e := split_at_edge p q (x:=P) (y:=P) (by omega) (by omega)
    obtain ⟨u,v,r,_⟩ := h (P+gap p) P P (by omega) (by omega) (Int.le_refl _) (Int.le_refl _)
    rw [r] at e
    simp at e
  · rintro ⟨hp,h⟩ j x y hj hi hx hy
    rw [steady p q hj (by omega) (by omega) (by omega),one_iff]
    have a := early_le p q hj
    have b := end_bound p q (x:=x) hj hy
    unfold base at hp
    omega

/-- On one notification the model checks both the open timing violation
    interval and the possibility of retaining stale data. Hold may be negative. -/
def sampled (su ho d a : Int) : Prop :=
  ¬ (a-su < d ∧ d < a+ho) ∧ ¬ a+ho ≤ d

theorem sampled_iff {su ho d a : Int} (z : 0 < su + ho) :
    sampled su ho d a ↔ d + su ≤ a := by
  unfold sampled
  omega

def allowed (P J D su ho : Int) : Prop :=
  safe p P J ∧
  ∀ j x y d a b : Int, 0 ≤ j → j ≤ J → P ≤ x → P ≤ y →
    0 ≤ d → d ≤ D → run p j x y = [(a,b)] → sampled su ho d a

theorem allowed_iff (q : Fit p) {P J D su ho : Int} (hJ : 0 ≤ J)
    (hD : 0 ≤ D) (z : 0 < su+ho) :
    allowed p P J D su ho ↔
    base p ≤ P ∧ J < P + gap p ∧ D + su ≤ earliest p J := by
  constructor
  · rintro ⟨good,w⟩
    obtain ⟨b,c⟩ := (safe_iff p q hJ).mp good
    obtain ⟨hj,hi,hmin⟩ := at_floor p q hJ
    have r := steady p q hj (x:=P) (y:=P) (by omega) (by omega) (by omega)
    have u := w _ P P D _ _ hj hi (Int.le_refl _) (Int.le_refl _) hD (Int.le_refl _) r
    rw [sampled_iff z,hmin] at u
    exact ⟨b,c,u⟩
  · rintro ⟨b,c,e⟩
    refine ⟨(safe_iff p q hJ).mpr ⟨b,c⟩,?_⟩
    intro j x y d a v hj hi hx hy _ hd he
    have lo := when_floor p q hj hi
    rw [steady p q hj (by omega) (by omega) (by omega)] at he
    simp only [List.cons.injEq,Prod.mk.injEq] at he
    rw [sampled_iff z]
    omega

#print axioms left_times
#print axioms right_times
#print axioms start_eq
#print axioms when_floor
#print axioms at_floor
#print axioms one_step
#print axioms two_step
#print axioms present
#print axioms ready_run
#print axioms steady
#print axioms split_at_edge
#print axioms end_bound
#print axioms first_short
#print axioms safe_iff
#print axioms sampled_iff
#print axioms allowed_iff

end Admission
