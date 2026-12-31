import Directed
/- Trigger guard for a cold transaction. A marker can be missing.
   A trigger pulse and a delayed data-independent request are different paths. -/
open Admission Actual Directed
namespace Entry
set_option maxHeartbeats 1400000

structure Clock where
  up : Int
  dn : Int
  high : Int

def saved (g : Clock) (x : Int) : Prop := g.up ≤ x ∧ g.up+g.high ≤ x+g.dn
instance (g : Clock) (x : Int) : Decidable (saved g x) := by unfold saved; infer_instance

variable (g : Clock) (p : Paths)
def emit (j x y : Int) : Wave :=
  if saved g x ∧ saved g y then run p j x y else []

def good (H e : Int) (w : Wave) : Prop :=
  ∃ a b, w = [(a,b)] ∧ a+H ≤ b ∧ e ≤ a

def proofGate (X Y U : Int) : Prop :=
  ∀ j x y : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y →
      good p.H (whenOn p j) (emit g p j x y)
def stableGate (X Y U : Int) : Prop :=
  ∀ j x y : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y → one p.H (emit g p j x y)
def dataGate (X Y U D su ho : Int) : Prop :=
  stableGate g p X Y U ∧
  ∀ j x y d a b : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y →
    0 ≤ d → d ≤ D → emit g p j x y = [(a,b)] → sampled su ho d a

theorem step_good (a b : Part) (e f : Prop) [Decidable e] [Decidable f]
    (H : Int)
    (present : (e ∧ a.u ≤ a.h) ∨ (f ∧ b.u ≤ b.h))
    (separate : b.l < a.v)
    (order : f → a.l ≤ b.h)
    (earlier : first a b ≤ a.u ∧ first a b ≤ b.u)
    (width : first a b+H ≤ last a b)
    (soloA : ¬ (f ∧ b.u ≤ b.h) → a.u+H ≤ a.v)
    (soloB : ¬ (e ∧ a.u ≤ a.h) → b.u+H ≤ b.v)
    (la : e → a.l < a.h) (lb : f → b.l < b.h) :
    good H (first a b) (step a b e f) := by
  unfold step
  by_cases x : e
  · rw [ite_eq_left x]
    by_cases y : f
    · rw [ite_eq_left y]
      unfold fire
      by_cases d : a.h < b.l
      · rw [ite_eq_left d]
        unfold serial
        by_cases q : a.h < a.u
        · have n : ¬ (e ∧ a.u ≤ a.h) := fun h => by omega
          have t : b.u ≤ b.h := (present.resolve_left n).2
          rw [ite_eq_left q,single,ite_eq_left t]
          exact ⟨_,_,rfl,soloB n,earlier.2⟩
        · rw [ite_eq_right q,ite_eq_right (by omega : ¬ a.v ≤ b.l)]
          have a1 := la x
          have b1 := lb y
          rw [first,ite_eq_left (by omega : a.l < b.l),last,ite_eq_left (by omega : a.h < b.h)] at width
          exact ⟨_,_,rfl,width,earlier.1⟩
      · rw [ite_eq_right d,ite_eq_right (Int.not_lt.mpr (order y))]
        have enough : first a b ≤ max a.h b.h := by rcases present with q|q <;> omega
        simp only [single,ite_true,enough]
        exact ⟨_,_,rfl,width,Int.le_refl _⟩
    · have n : ¬ (f ∧ b.u ≤ b.h) := fun h => y h.1
      rw [ite_eq_right y,single,ite_eq_left (present.resolve_right n).2]
      exact ⟨_,_,rfl,soloA n,earlier.1⟩
  · have n : ¬ (e ∧ a.u ≤ a.h) := fun h => x h.1
    obtain ⟨v,h⟩ := present.resolve_left n
    rw [ite_eq_right x,ite_eq_left v,single,ite_eq_left h]
    exact ⟨_,_,rfl,soloB n,earlier.2⟩

def A (x : Int) := p.w ≤ x ∧ p.a+p.r ≤ x+p.d
def B (y : Int) := p.w ≤ y ∧ p.s+p.u ≤ y+p.d

def Enough (X Y U : Int) : Prop :=
  U < X+gap p ∧ p.a ≤ p.s+1 ∧ tall p X Y U ∧
  (A p X ∨ B p Y) ∧
  (¬B p Y → p.a+p.r+p.H ≤ X+p.d+p.f ∧ p.k+p.o+p.H ≤ p.s) ∧
  (¬A p X → p.s+p.u+p.H ≤ Y+p.d+p.g)

variable {X Y U V D su ho : Int}
theorem guarantee (q : Fit p) (qg : saved g X ∧ saved g Y)
    (z : Enough p X Y U) : proofGate g p X Y U := by
  rintro j x y hj hu hx hy
  obtain ⟨l,t,w,a,b,d⟩ := z
  have xg : saved g x := by unfold saved at *; omega
  have yg : saved g y := by unfold saved at *; omega
  rw [emit,ite_eq_left ⟨xg,yg⟩,run,← start_eq p q hj]
  have wh := w j x y hj hu hx hy
  rw [← start_eq p q hj] at wh
  have sep : (right p j y).l < (left p j x).v := by
    rw [right_times p q hj,left_times p q]
    unfold gap at l
    dsimp only
    omega
  have ax : A p X → (p.w ≤ x ∧ (left p j x).l < (left p j x).h) ∧
                    (left p j x).u ≤ (left p j x).h := by
    rw [left_times p q]
    dsimp only
    unfold A
    have clip := q.clip
    have v := q.live
    unfold gap at l
    split <;> omega
  have by' : B p Y → (p.w ≤ y ∧ (right p j y).l < (right p j y).h) ∧
                    (right p j y).u ≤ (right p j y).h := by
    rw [right_times p q hj]
    dsimp only
    unfold B
    have v := q.live
    omega
  apply step_good _ _ _ _ _ (Or.imp ax by' a) sep _ _ wh
  · intro n
    obtain ⟨f,r⟩ := b (fun m => n (by' m))
    rw [left_times p q]
    dsimp only
    unfold gap at l
    split <;> omega
  · intro n
    have r := d (fun m => n (ax m))
    rw [right_times p q hj]
    dsimp only; omega
  · exact fun h => h.2
  · exact fun h => h.2
  · rw [left_times p q,right_times p q hj]
    dsimp only
    have k := q.marks
    omega
  · rw [start_eq p q hj,left_times p q,right_times p q hj]
    dsimp only [whenOn]
    omega

theorem visible (hu : 0 ≤ U) (z : stableGate g p X Y U) :
    (saved g X ∧ saved g Y) ∧ stable p X Y U := by
  have h : saved g X ∧ saved g Y := by
    apply Classical.byContradiction; intro n
    obtain ⟨a,b,r,_⟩ := z 0 X Y (Int.le_refl _) hu (Int.le_refl _) (Int.le_refl _)
    rw [emit,ite_eq_right n] at r
    cases r
  refine ⟨h,?_⟩
  intro j x y hj hi hx hy
  have t := z j x y hj hi hx hy
  rw [emit,ite_eq_left (by unfold saved at *; omega : saved g x ∧ saved g y)] at t
  exact t

theorem raw_data (hu : 0 ≤ U) (z : dataGate g p X Y U D su ho) :
    accept p X Y U D su ho := by
  obtain ⟨w,v⟩ := visible g p hu z.1
  refine ⟨v,?_⟩
  intro j x y d a b hj hi hx hy hd hm r
  apply z.2 j x y d a b hj hi hx hy hd hm
  rw [emit,ite_eq_left (by unfold saved at *; omega : saved g x ∧ saved g y)]
  exact r

theorem pulse (z : proofGate g p X Y U) : stableGate g p X Y U := by
  intro j x y hj hi hx hy
  obtain ⟨a,b,r,w,_⟩ := z j x y hj hi hx hy
  exact ⟨a,b,r,w⟩

theorem reads (q : Fit p) (z : proofGate g p X Y U) (t : D+su ≤ earliest p U)
    (ck : 0 < su+ho) : dataGate g p X Y U D su ho := by
  refine ⟨pulse g p z,?_⟩
  intro j x y d a b hj hi hx hy _ hm r
  obtain ⟨i,k,v,_,l⟩ := z j x y hj hi hx hy
  rw [v] at r
  simp only [List.cons.injEq,Prod.mk.injEq] at r
  have cut := when_floor p q hj hi
  rw [sampled_iff ck]
  omega

def F0 : Clock := ⟨47,77,56⟩
def F1 : Clock := ⟨32,56,42⟩
def F2 : Clock := ⟨17,35,25⟩
def F3 : Clock := ⟨14,33,27⟩
def B0 : Clock := ⟨52,78,56⟩
def B1 : Clock := ⟨32,56,42⟩
def B2 : Clock := ⟨17,29,25⟩
def B3 : Clock := ⟨15,28,26⟩

def width (floor c X Y U : Int) :=
  floor ≤ X ∧ floor ≤ Y ∧ (131 ≤ Y ∨ 132 ≤ X ∨ (131 ≤ X ∧ U = 0 ∧ c ≤ Y))

theorem force_front (hu : 0 ≤ U) (z : stableGate F0 f0I X Y U) :
    width 47 76 X Y U := by
  obtain ⟨⟨a,b⟩,h⟩ := visible F0 f0I hu z
  have reject {j x y : Int} (l : 0 ≤ j) (d : ¬ one f0I.H (run f0I j x y)) :
      j ≤ U → X ≤ x → Y ≤ y → False := fun ij ix iy => d (h j x y l ij ix iy)
  have u : ¬ one f0I.H (run f0I 0 130 130) := by
    change ¬ one 139 [(601,739)]
    rw [one_iff]; decide
  have v : ¬ one f0I.H (run f0I 1 131 130) := by
    change ¬ one 139 [(601,739)]
    rw [one_iff]; decide
  have w : ¬ one f0I.H (run f0I 0 131 75) := by
    change ¬ one 139 [(602,740)]
    rw [one_iff]; decide
  have r : ¬ (X ≤ 130 ∧ Y ≤ 130) := fun h => reject (by decide) u hu h.1 h.2
  have s : ¬ (1 ≤ U ∧ X ≤ 131 ∧ Y ≤ 130) :=
    fun h => reject (by decide) v h.1 h.2.1 h.2.2
  have t : ¬ (X ≤ 131 ∧ Y ≤ 75) := fun h => reject (by decide) w hu h.1 h.2
  dsimp only [saved,F0] at a b
  unfold width
  omega

theorem force_back (hu : 0 ≤ U) (z : stableGate B0 b0I X Y U) :
    width 52 82 X Y U := by
  obtain ⟨⟨a,b⟩,h⟩ := visible B0 b0I hu z
  have reject {j x y : Int} (l : 0 ≤ j) (d : ¬ one b0I.H (run b0I j x y)) :
      j ≤ U → X ≤ x → Y ≤ y → False := fun ij ix iy => d (h j x y l ij ix iy)
  have u : ¬ one b0I.H (run b0I 0 130 130) := by
    change ¬ one 136 [(606,741)]
    rw [one_iff]; decide
  have v : ¬ one b0I.H (run b0I 1 131 130) := by
    change ¬ one 136 [(606,741)]
    rw [one_iff]; decide
  have w : ¬ one b0I.H (run b0I 0 131 81) := by
    change ¬ one 136 [(607,742)]
    rw [one_iff]; decide
  have r : ¬ (X ≤ 130 ∧ Y ≤ 130) := fun h => reject (by decide) u hu h.1 h.2
  have s : ¬ (1 ≤ U ∧ X ≤ 131 ∧ Y ≤ 130) :=
    fun h => reject (by decide) v h.1 h.2.1 h.2.2
  have t : ¬ (X ≤ 131 ∧ Y ≤ 81) := fun h => reject (by decide) w hu h.1 h.2
  dsimp only [saved,B0] at a b
  unfold width
  omega

local macro "checkPath " ok:ident " with " clk:ident " and " prof:ident : tactic =>
  `(tactic| (
    apply guarantee _ _ $ok
    · unfold saved $clk
      dsimp only
      omega
    · refine ⟨?_,by decide,?_,?_,?_,?_⟩
      · unfold gap $prof
        dsimp only
        omega
      · intro j x y hj hu hx hy
        unfold stopAt
        rw [left_times _ $ok,right_times _ $ok hj]
        unfold $prof
        dsimp only [last,whenOn]
        repeat' split
        all_goals omega
      · unfold A B $prof
        dsimp only
        omega
      · unfold B $prof
        dsimp only
        omega
      · unfold A $prof
        dsimp only
        omega))

theorem front_ready (w : width 47 76 X Y U) (i : U ≤ X+40) (j : V ≤ Y+41) :
    proofGate F0 f0I X Y U ∧ proofGate F0 f0J Y X V ∧
    proofGate F1 f1I X Y U ∧ proofGate F1 f1J Y X V ∧
    proofGate F2 f2I X Y U ∧ proofGate F2 f2J Y X V ∧
    proofGate F3 f3I X Y U ∧ proofGate F3 f3J Y X V := by
  unfold width at w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · checkPath fit_f0I with F0 and f0I
  · checkPath fit_f0J with F0 and f0J
  · checkPath fit_f1I with F1 and f1I
  · checkPath fit_f1J with F1 and f1J
  · checkPath fit_f2I with F2 and f2I
  · checkPath fit_f2J with F2 and f2J
  · checkPath fit_f3I with F3 and f3I
  · checkPath fit_f3J with F3 and f3J

theorem back_ready (w : width 52 82 X Y U) (i : U ≤ X+33) (j : V ≤ Y+34) :
    proofGate B0 b0I X Y U ∧ proofGate B0 b0J Y X V ∧
    proofGate B1 b1I X Y U ∧ proofGate B1 b1J Y X V ∧
    proofGate B2 b2I X Y U ∧ proofGate B2 b2J Y X V ∧
    proofGate B3 b3I X Y U ∧ proofGate B3 b3J Y X V := by
  unfold width at w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · checkPath fit_b0I with B0 and b0I
  · checkPath fit_b0J with B0 and b0J
  · checkPath fit_b1I with B1 and b1I
  · checkPath fit_b1J with B1 and b1J
  · checkPath fit_b2I with B2 and b2I
  · checkPath fit_b2J with B2 and b2J
  · checkPath fit_b3I with B3 and b3I
  · checkPath fit_b3J with B3 and b3J

def ClosedIn (X Y U V : Int) :=
  stableGate B0 b0I X Y U ∧
  stableGate B0 b0J Y X V ∧
  stableGate B1 b1I X Y U ∧
  stableGate B1 b1J Y X V ∧
  stableGate B2 b2I X Y U ∧
  stableGate B2 b2J Y X V ∧
  stableGate B3 b3I X Y U ∧
  stableGate B3 b3J Y X V
theorem closedIn_iff (hu : 0 ≤ U) (hv : 0 ≤ V) :
    ClosedIn X Y U V ↔ width 52 82 X Y U ∧ U ≤ X+33 ∧ V ≤ Y+34 := by
  constructor
  · rintro ⟨a,_,_,_,i,j,_,_⟩
    have w := force_back hu a
    have x : 52 ≤ X := w.1
    have y : 52 ≤ Y := w.2.1
    have l := ((stable_iff b2I fit_b2I
      (ready_mono _ (x := 52) (by unfold Ready; decide) x)
      (ready_mono _ (x := 52) (by unfold Ready; decide) y)).mp
      (visible _ _ hu i).2).1
    have r := ((stable_iff b2J fit_b2J
      (ready_mono _ (x := 52) (by unfold Ready; decide) y)
      (ready_mono _ (x := 52) (by unfold Ready; decide) x)).mp
      (visible _ _ hv j).2).1
    dsimp only [gap,b2I] at l
    dsimp only [gap,b2J] at r
    exact ⟨w,by omega,by omega⟩
  · rintro ⟨w,i,j⟩
    obtain ⟨a,b,c,d,e,f,g,h⟩ := back_ready w i j
    exact ⟨pulse _ _ a,pulse _ _ b,pulse _ _ c,pulse _ _ d,
      pulse _ _ e,pulse _ _ f,pulse _ _ g,pulse _ _ h⟩

def PinsIn (X Y U V D : Int) :=
  dataGate F0 f0I X Y U D 28 (3) ∧
  dataGate F0 f0I X Y U D 42 (-13) ∧
  dataGate F0 f0J Y X V D 28 (3) ∧
  dataGate F0 f0J Y X V D 42 (-13) ∧
  dataGate F1 f1I X Y U D 24 (-5) ∧
  dataGate F1 f1I X Y U D 30 (-11) ∧
  dataGate F1 f1J Y X V D 24 (-5) ∧
  dataGate F1 f1J Y X V D 30 (-11) ∧
  dataGate F2 f2I X Y U D 19 (-10) ∧
  dataGate F2 f2I X Y U D 15 (-6) ∧
  dataGate F2 f2J Y X V D 19 (-10) ∧
  dataGate F2 f2J Y X V D 15 (-6) ∧
  dataGate F3 f3I X Y U D 16 (-8) ∧
  dataGate F3 f3I X Y U D 12 (-4) ∧
  dataGate F3 f3J Y X V D 16 (-8) ∧
  dataGate F3 f3J Y X V D 12 (-4)

theorem pinsIn_iff (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D) :
    PinsIn X Y U V D ↔
      width 47 76 X Y U ∧ U ≤ X+40 ∧ V ≤ Y+41 ∧ D ≤ Latest U V := by
  constructor
  · rintro ⟨a,_,_,_,_,_,_,_,t,_,z,_,i,_,j,_⟩
    have w := force_front hu a.1
    have x : 47 ≤ X := w.1
    have y : 47 ≤ Y := w.2.1
    have l := ((stable_iff f3I fit_f3I
      (ready_mono _ (x := 47) (by unfold Ready; decide) x)
      (ready_mono _ (x := 47) (by unfold Ready; decide) y)).mp
      (visible _ _ hu i.1).2).1
    have r := ((stable_iff f3J fit_f3J
      (ready_mono _ (x := 47) (by unfold Ready; decide) y)
      (ready_mono _ (x := 47) (by unfold Ready; decide) x)).mp
      (visible _ _ hv j.1).2).1
    have e := ((accept_iff f2I fit_f2I
      (ready_mono _ (x := 47) (by unfold Ready; decide) x)
      (ready_mono _ (x := 47) (by unfold Ready; decide) y) hu hd
      (su:=19) (ho:=-10) (by decide)).mp (raw_data _ _ hu t)).2
    have f := ((accept_iff f2J fit_f2J
      (ready_mono _ (x := 47) (by unfold Ready; decide) y)
      (ready_mono _ (x := 47) (by unfold Ready; decide) x) hv hd
      (su:=19) (ho:=-10) (by decide)).mp (raw_data _ _ hv z)).2
    dsimp only [gap,f3I] at l
    dsimp only [gap,f3J] at r
    dsimp only [earliest,f2I,f2J] at e f
    exact ⟨w,by omega,by omega,by unfold Latest; omega⟩
  · rintro ⟨w,i,j,t⟩
    obtain ⟨a,b,c,d,e,f,g,h⟩ := front_ready w i j
    unfold Latest at t
    refine ⟨reads _ _ fit_f0I a ?_ (by decide),
      reads _ _ fit_f0I a ?_ (by decide),
      reads _ _ fit_f0J b ?_ (by decide),
      reads _ _ fit_f0J b ?_ (by decide),
      reads _ _ fit_f1I c ?_ (by decide),
      reads _ _ fit_f1I c ?_ (by decide),
      reads _ _ fit_f1J d ?_ (by decide),
      reads _ _ fit_f1J d ?_ (by decide),
      reads _ _ fit_f2I e ?_ (by decide),
      reads _ _ fit_f2I e ?_ (by decide),
      reads _ _ fit_f2J f ?_ (by decide),
      reads _ _ fit_f2J f ?_ (by decide),
      reads _ _ fit_f3I g ?_ (by decide),
      reads _ _ fit_f3I g ?_ (by decide),
      reads _ _ fit_f3J h ?_ (by decide),
      reads _ _ fit_f3J h ?_ (by decide)⟩
    all_goals dsimp only [earliest,f0I,f0J,f1I,f1J,f2I,f2J,f3I,f3J]
    all_goals omega

theorem both_iff (hu : 0 ≤ U) (hv : 0 ≤ V) (hd : 0 ≤ D) :
    (PinsIn X Y U V D ∧ ClosedIn X Y U V) ↔
    width 52 82 X Y U ∧ U ≤ X+33 ∧ V ≤ Y+34 ∧ D ≤ Latest U V := by
  rw [pinsIn_iff hu hv hd,closedIn_iff hu hv]
  constructor
  · rintro ⟨⟨_,_,_,t⟩,w,i,j⟩; exact ⟨w,i,j,t⟩
  · rintro ⟨w,i,j,t⟩
    have f : width 47 76 X Y U := by unfold width at *; omega
    exact ⟨⟨f,by omega,by omega,t⟩,w,i,j⟩

/-- With equal lower bounds and equal skew radii, we recover the old answers. -/
theorem conservative (hu : 0 ≤ U) (hd : 0 ≤ D) :
    (PinsIn X X U U D ↔ Actual.Pins X U D) ∧
    (ClosedIn X X U U ↔ Actual.Closed X U) := by
  rw [pinsIn_iff hu hu hd,Actual.pins_iff hu hd,closedIn_iff hu hu,Actual.closed_iff hu]
  unfold width Latest
  constructor <;> omega

#print axioms step_good
#print axioms guarantee
#print axioms visible
#print axioms raw_data
#print axioms pulse
#print axioms reads
#print axioms force_front
#print axioms force_back
#print axioms front_ready
#print axioms back_ready
#print axioms closedIn_iff
#print axioms pinsIn_iff
#print axioms both_iff
#print axioms conservative
end Entry
