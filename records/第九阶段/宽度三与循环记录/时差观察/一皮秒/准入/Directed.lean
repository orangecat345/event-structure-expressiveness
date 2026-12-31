import Profiles

/- New proof for different lower bounds and directional skew budgets.
   Uses the sealed run, one and sampled predicates from the earlier experiment. -/
open Admission Actual
namespace Directed
set_option maxHeartbeats 1500000

variable (p : Paths)
def Ready (x : Int) : Prop := p.w ≤ x ∧ p.a+p.r ≤ x+p.d ∧ p.s+p.u ≤ x+p.d

theorem ready_mono {x y : Int} (a : Ready p x) (b : x ≤ y) : Ready p y := by
  unfold Ready at *
  omega

theorem prepared (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : Ready p x) (hy : Ready p y) (cut : j ≤ x + gap p) :
    Live (left p j x) ∧ Live (right p j y) ∧ (left p j x).l < (right p j y).h := by
  unfold Ready at hx hy
  have b := q.clip
  have c := q.live
  have d := q.marks
  unfold gap at cut
  rw [left_times p q, right_times p q hj]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> dsimp only
  · split <;> omega
  · split <;> omega
  all_goals omega

theorem raw_run (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : Ready p x) (hy : Ready p y) (cut : j ≤ x + gap p) :
    run p j x y = fire (left p j x) (right p j y) := by
  obtain ⟨⟨a,b,_⟩,⟨e,f,_⟩,_⟩ := prepared p q hj hx hy cut
  have z := hx
  have w := hy
  unfold Ready at z w
  have h1 : p.w ≤ x ∧ (left p j x).l < (left p j x).h := by omega
  have h2 : p.w ≤ y ∧ (right p j y).l < (right p j y).h := by omega
  simp [run,step,h1,h2]

theorem together (q : Fit p) {j x y : Int} (hj : 0 ≤ j)
    (hx : Ready p x) (hy : Ready p y) (cut : j < x + gap p) :
    run p j x y = [(whenOn p j,stopAt p j x y)] := by
  obtain ⟨a,b,c⟩ := prepared p q hj hx hy (Int.le_of_lt cut)
  have d : (right p j y).l < (left p j x).v := by
    rw [left_times p q, right_times p q hj]
    dsimp only
    unfold gap at cut
    omega
  rw [raw_run p q hj hx hy (Int.le_of_lt cut),one_step _ _ a b c d,start_eq p q hj]
  rfl

theorem split_when (q : Fit p) {x y : Int}
    (hx : Ready p x) (hy : Ready p y) :
    (run p (x+gap p) x y).length = 2 := by
  unfold Ready at hx hy
  have b := q.barrier
  have m := q.enough
  have hj : 0 ≤ x+gap p := by omega

  obtain ⟨r,s,_⟩ := prepared p q hj hx hy (Int.le_refl _)
  have t : (left p (x+gap p) x).v ≤ (right p (x+gap p) y).l := by
    rw [left_times p q, right_times p q hj]
    unfold gap
    dsimp only
    omega
  rw [raw_run p q hj hx hy (Int.le_refl _),two_step _ _ r s t]
  rfl


variable {X Y U V D su ho : Int}

/-- Early wire x has an independent lower bound X. U bounds this direction. -/
def stable (X Y U : Int) : Prop :=
  ∀ j x y : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y → one p.H (run p j x y)
def tall (X Y U : Int) : Prop :=
  ∀ j x y : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y →
    whenOn p j + p.H ≤ stopAt p j x y
def accept (X Y U D su ho : Int) : Prop :=
  stable p X Y U ∧
  ∀ j x y d a b : Int, 0 ≤ j → j ≤ U → X ≤ x → Y ≤ y →
    0 ≤ d → d ≤ D → run p j x y = [(a,b)] → sampled su ho d a

theorem stable_iff (q : Fit p) (qx : Ready p X) (qy : Ready p Y) :
    stable p X Y U ↔ U < X + gap p ∧ tall p X Y U := by
  constructor
  · intro h
    have n : U < X + gap p := by
      apply Classical.byContradiction; intro g
      have e := split_when p q qx qy
      have m := q.enough
      have b := q.barrier
      obtain ⟨a,t,v,_⟩ := h (X+gap p) X Y
        (by unfold Ready at qx; omega) (by omega) (Int.le_refl _) (Int.le_refl _)
      rw [v] at e
      simp at e
    refine ⟨n,?_⟩
    intro j x y hj hu hx hy
    have u := h j x y hj hu hx hy
    rw [together p q hj (ready_mono p qx hx) (ready_mono p qy hy) (by omega), one_iff] at u
    exact u
  · rintro ⟨a,b⟩ j x y hj hu hx hy
    rw [together p q hj (ready_mono p qx hx) (ready_mono p qy hy) (by omega), one_iff]
    exact b j x y hj hu hx hy

theorem accept_iff (q : Fit p) (qx : Ready p X) (qy : Ready p Y)
    (hu : 0 ≤ U) (hd : 0 ≤ D) (g : 0 < su + ho) :
    accept p X Y U D su ho ↔ stable p X Y U ∧ D + su ≤ earliest p U := by
  constructor
  · rintro ⟨h,w⟩
    obtain ⟨l,_⟩ := (stable_iff p q qx qy).mp h
    obtain ⟨hj,hi,hmin⟩ := at_floor p q hu
    have r := together p q hj qx qy (by omega)
    have u := w _ X Y D _ _ hj hi (Int.le_refl _) (Int.le_refl _) hd (Int.le_refl _) r
    rw [sampled_iff g,hmin] at u
    exact ⟨h,u⟩
  · rintro ⟨h,e⟩
    obtain ⟨l,_⟩ := (stable_iff p q qx qy).mp h
    refine ⟨h,?_⟩
    intro j x y d a v hj hi hx hy _ he r
    have lo := when_floor p q hj hi
    rw [together p q hj (ready_mono p qx hx) (ready_mono p qy hy) (by omega)] at r
    simp only [List.cons.injEq,Prod.mk.injEq] at r
    rw [sampled_iff g]
    omega

def Wide (X Y U : Int) := 131 ≤ Y ∨ 132 ≤ X ∨ (131 ≤ X ∧ U = 0)


local macro "solveHeight " ok:ident " on " prof:ident : tactic =>
  `(tactic| (
    intro j x y hj hu hx hy
    unfold stopAt
    rw [left_times _ $ok,right_times _ $ok hj]
    unfold $prof
    dsimp only [last,whenOn]
    repeat' split
    all_goals omega))

private theorem widths_f (hu : 0 ≤ U) (h : tall f0I X Y U) : Wide X Y U := by
  have a : 131 ≤ X ∨ 131 ≤ Y := by
    apply Classical.byContradiction
    intro f
    have r := h 0 130 130 (by decide) hu (by omega) (by omega)
    exact (by decide : ¬ whenOn f0I 0 + f0I.H ≤ stopAt f0I 0 130 130) r
  unfold Wide
  apply Classical.byContradiction
  intro f
  have r := h 1 131 130 (by decide) (by omega) (by omega) (by omega)
  exact (by decide : ¬ whenOn f0I 1 + f0I.H ≤ stopAt f0I 1 131 130) r

private theorem heights_f (h1 : 76 ≤ X) (h2 : 76 ≤ Y) (h : Wide X Y U) :
    tall f0I X Y U ∧ tall f0J Y X V ∧ tall f1I X Y U ∧ tall f1J Y X V ∧
    tall f2I X Y U ∧ tall f2J Y X V ∧ tall f3I X Y U ∧ tall f3J Y X V := by
  unfold Wide at h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · solveHeight fit_f0I on f0I
  · solveHeight fit_f0J on f0J
  · solveHeight fit_f1I on f1I
  · solveHeight fit_f1J on f1J
  · solveHeight fit_f2I on f2I
  · solveHeight fit_f2J on f2J
  · solveHeight fit_f3I on f3I
  · solveHeight fit_f3J on f3J

def Panel (X Y U V : Int) : Prop :=
  stable f0I X Y U ∧
  stable f0J Y X V ∧
  stable f1I X Y U ∧
  stable f1J Y X V ∧
  stable f2I X Y U ∧
  stable f2J Y X V ∧
  stable f3I X Y U ∧
  stable f3J Y X V

theorem panel_iff (hx : 76 ≤ X) (hy : 76 ≤ Y) (hu : 0 ≤ U) :
    Panel X Y U V ↔
    Wide X Y U ∧ U ≤ X+40 ∧ V ≤ Y+41 := by
  unfold Panel
  rw [stable_iff _ fit_f0I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hy),
      stable_iff _ fit_f0J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hx),
      stable_iff _ fit_f1I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hy),
      stable_iff _ fit_f1J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hx),
      stable_iff _ fit_f2I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hy),
      stable_iff _ fit_f2J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hx),
      stable_iff _ fit_f3I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hy),
      stable_iff _ fit_f3J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 76) (by unfold Ready; decide) hx)]
  simp only [show gap f0I = 98 by decide,
       show gap f0J = 98 by decide,
       show gap f1I = 79 by decide,
       show gap f1J = 79 by decide,
       show gap f2I = 42 by decide,
       show gap f2J = 43 by decide,
       show gap f3I = 41 by decide,
       show gap f3J = 42 by decide]
  constructor
  · rintro ⟨⟨a,t⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩,⟨f,_⟩,⟨g,_⟩,⟨i,_⟩⟩
    exact ⟨widths_f hu t,by omega,by omega⟩
  · rintro ⟨w,r,u⟩
    obtain ⟨a,b,c,d,e,f,g,i⟩ := heights_f (V:=V) hx hy w
    exact ⟨⟨by omega,a⟩,⟨by omega,b⟩,⟨by omega,c⟩,⟨by omega,d⟩,
      ⟨by omega,e⟩,⟨by omega,f⟩,⟨by omega,g⟩,⟨by omega,i⟩⟩


private theorem widths_b (hu : 0 ≤ U) (h : tall b0I X Y U) : Wide X Y U := by
  have a : 131 ≤ X ∨ 131 ≤ Y := by
    apply Classical.byContradiction
    intro f
    have r := h 0 130 130 (by decide) hu (by omega) (by omega)
    exact (by decide : ¬ whenOn b0I 0 + b0I.H ≤ stopAt b0I 0 130 130) r
  unfold Wide
  apply Classical.byContradiction
  intro f
  have r := h 1 131 130 (by decide) (by omega) (by omega) (by omega)
  exact (by decide : ¬ whenOn b0I 1 + b0I.H ≤ stopAt b0I 1 131 130) r

private theorem heights_b (h1 : 82 ≤ X) (h2 : 82 ≤ Y) (h : Wide X Y U) :
    tall b0I X Y U ∧ tall b0J Y X V ∧ tall b1I X Y U ∧ tall b1J Y X V ∧
    tall b2I X Y U ∧ tall b2J Y X V ∧ tall b3I X Y U ∧ tall b3J Y X V := by
  unfold Wide at h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · solveHeight fit_b0I on b0I
  · solveHeight fit_b0J on b0J
  · solveHeight fit_b1I on b1I
  · solveHeight fit_b1J on b1J
  · solveHeight fit_b2I on b2I
  · solveHeight fit_b2J on b2J
  · solveHeight fit_b3I on b3I
  · solveHeight fit_b3J on b3J

def Loop (X Y U V : Int) : Prop :=
  stable b0I X Y U ∧
  stable b0J Y X V ∧
  stable b1I X Y U ∧
  stable b1J Y X V ∧
  stable b2I X Y U ∧
  stable b2J Y X V ∧
  stable b3I X Y U ∧
  stable b3J Y X V

theorem loop_iff (hx : 82 ≤ X) (hy : 82 ≤ Y) (hu : 0 ≤ U) :
    Loop X Y U V ↔
    Wide X Y U ∧ U ≤ X+33 ∧ V ≤ Y+34 := by
  unfold Loop
  rw [stable_iff _ fit_b0I (ready_mono _ (x := 82) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hy),
      stable_iff _ fit_b0J (ready_mono _ (x := 82) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hx),
      stable_iff _ fit_b1I (ready_mono _ (x := 82) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hy),
      stable_iff _ fit_b1J (ready_mono _ (x := 82) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hx),
      stable_iff _ fit_b2I (ready_mono _ (x := 82) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hy),
      stable_iff _ fit_b2J (ready_mono _ (x := 82) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hx),
      stable_iff _ fit_b3I (ready_mono _ (x := 82) (by unfold Ready; decide) hx)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hy),
      stable_iff _ fit_b3J (ready_mono _ (x := 82) (by unfold Ready; decide) hy)
          (ready_mono _ (x := 82) (by unfold Ready; decide) hx)]
  simp only [show gap b0I = 94 by decide,
       show gap b0J = 94 by decide,
       show gap b1I = 77 by decide,
       show gap b1J = 77 by decide,
       show gap b2I = 34 by decide,
       show gap b2J = 35 by decide,
       show gap b3I = 36 by decide,
       show gap b3J = 37 by decide]
  constructor
  · rintro ⟨⟨a,t⟩,⟨b,_⟩,⟨c,_⟩,⟨d,_⟩,⟨e,_⟩,⟨f,_⟩,⟨g,_⟩,⟨i,_⟩⟩
    exact ⟨widths_b hu t,by omega,by omega⟩
  · rintro ⟨w,r,u⟩
    obtain ⟨a,b,c,d,e,f,g,i⟩ := heights_b (V:=V) hx hy w
    exact ⟨⟨by omega,a⟩,⟨by omega,b⟩,⟨by omega,c⟩,⟨by omega,d⟩,
      ⟨by omega,e⟩,⟨by omega,f⟩,⟨by omega,g⟩,⟨by omega,i⟩⟩


/-- One optional change on the I data wire. Both final values tested.
    U bounds I-leading skew, V bounds J-leading skew. -/
def Pins2 (X Y U V D : Int) : Prop :=
  accept f0I X Y U D 28 (3) ∧
  accept f0I X Y U D 42 (-13) ∧
  accept f0J Y X V D 28 (3) ∧
  accept f0J Y X V D 42 (-13) ∧
  accept f1I X Y U D 24 (-5) ∧
  accept f1I X Y U D 30 (-11) ∧
  accept f1J Y X V D 24 (-5) ∧
  accept f1J Y X V D 30 (-11) ∧
  accept f2I X Y U D 19 (-10) ∧
  accept f2I X Y U D 15 (-6) ∧
  accept f2J Y X V D 19 (-10) ∧
  accept f2J Y X V D 15 (-6) ∧
  accept f3I X Y U D 16 (-8) ∧
  accept f3I X Y U D 12 (-4) ∧
  accept f3J Y X V D 16 (-8) ∧
  accept f3J Y X V D 12 (-4)

def Latest (U V : Int) := min (max 79 (239-U)) (max 80 (240-V))

theorem pins2_iff (hx : 76 ≤ X) (hy : 76 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hd : 0 ≤ D) :
    Pins2 X Y U V D ↔
    Wide X Y U ∧ U ≤ X+40 ∧ V ≤ Y+41 ∧ D ≤ Latest U V := by
  have h : Pins2 X Y U V D ↔ Panel X Y U V ∧ D ≤ Latest U V := by
    unfold Pins2 Panel Latest
    rw [accept_iff _ fit_f0I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f0I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f0J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f0J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f1I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f1I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f1J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f1J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f2I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f2I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f2J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f2J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f3I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f3I (ready_mono _ (x := 76) (by unfold Ready; decide) hx)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hy) hu hd (by decide),
        accept_iff _ fit_f3J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide),
        accept_iff _ fit_f3J (ready_mono _ (x := 76) (by unfold Ready; decide) hy)
            (ready_mono _ (x := 76) (by unfold Ready; decide) hx) hv hd (by decide)]
    have data :
      (D+28 ≤ earliest f0I U ∧
       D+42 ≤ earliest f0I U ∧
       D+28 ≤ earliest f0J V ∧
       D+42 ≤ earliest f0J V ∧
       D+24 ≤ earliest f1I U ∧
       D+30 ≤ earliest f1I U ∧
       D+24 ≤ earliest f1J V ∧
       D+30 ≤ earliest f1J V ∧
       D+19 ≤ earliest f2I U ∧
       D+15 ≤ earliest f2I U ∧
       D+19 ≤ earliest f2J V ∧
       D+15 ≤ earliest f2J V ∧
       D+16 ≤ earliest f3I U ∧
       D+12 ≤ earliest f3I U ∧
       D+16 ≤ earliest f3J V ∧
       D+12 ≤ earliest f3J V) ↔
        D ≤ min (max 79 (239-U)) (max 80 (240-V)) := by
      constructor
      · rintro ⟨_,_,_,_,_,_,_,_,q,_,r,_,_,_,_,_⟩
        dsimp only [earliest,f2I,f2J] at q r
        omega
      · intro t
        dsimp only [earliest,f0I,f0J,f1I,f1J,f2I,f2J,f3I,f3J]
        repeat' apply And.intro
        all_goals omega
    rw [← data]
    constructor
    · rintro ⟨⟨r,a⟩,⟨_,b⟩,⟨s,c⟩,⟨_,d⟩,⟨t,e⟩,⟨_,f⟩,⟨u,g⟩,⟨_,h⟩,⟨v,i⟩,⟨_,j⟩,⟨w,k⟩,⟨_,l⟩,⟨x,m⟩,⟨_,n⟩,⟨y,o⟩,⟨_,p⟩⟩
      exact ⟨⟨r,s,t,u,v,w,x,y⟩, a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩
    · rintro ⟨⟨r,s,t,u,v,w,x,y⟩,a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩
      exact ⟨⟨r,a⟩,⟨r,b⟩,⟨s,c⟩,⟨s,d⟩,⟨t,e⟩,⟨t,f⟩,⟨u,g⟩,⟨u,h⟩,⟨v,i⟩,⟨v,j⟩,⟨w,k⟩,⟨w,l⟩,⟨x,m⟩,⟨x,n⟩,⟨y,o⟩,⟨y,p⟩⟩
  rw [h, panel_iff hx hy hu]
  simp only [and_assoc]

theorem combined (hx : 82 ≤ X) (hy : 82 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hd : 0 ≤ D) :
    (Pins2 X Y U V D ∧ Loop X Y U V) ↔
    Wide X Y U ∧ U ≤ X+33 ∧ V ≤ Y+34 ∧ D ≤ Latest U V := by
  rw [pins2_iff (by omega) (by omega) hu hv hd, loop_iff hx hy hu]
  constructor
  · rintro ⟨⟨_,_,_,k⟩,w,m,n⟩; exact ⟨w,m,n,k⟩
  · rintro ⟨w,m,n,k⟩; exact ⟨⟨w,by omega,by omega,k⟩,w,m,n⟩

theorem ties :
    Pins2 131 130 0 0 239 ∧ ¬ Pins2 131 130 1 0 0 ∧
    Pins2 132 76 172 117 79 ∧ Pins2 76 131 116 172 80 := by
  simp only [pins2_iff (by decide : (76:Int) ≤ 131) (by decide : (76:Int) ≤ 130)
    (by decide : (0:Int) ≤ 0) (by decide : (0:Int) ≤ 0) (by decide : (0:Int) ≤ 239)]
  rw [pins2_iff (by decide) (by decide) (by decide) (by decide) (by decide),
      pins2_iff (by decide) (by decide) (by decide) (by decide) (by decide),
      pins2_iff (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold Wide Latest
  decide

#print axioms ready_mono
#print axioms prepared
#print axioms raw_run
#print axioms together
#print axioms split_when
#print axioms stable_iff
#print axioms accept_iff
#print axioms panel_iff
#print axioms loop_iff
#print axioms pins2_iff
#print axioms combined
#print axioms ties
end Directed
