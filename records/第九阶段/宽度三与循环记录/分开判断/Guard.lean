import Entry
/- Operational observation after composing lanes. The fixed contract is
   simultaneous acceptance at the two different sets of path profiles.
   U,V are directed skew budgets. D is a data-arrival budget for the pins. -/
namespace Separate
open Entry Directed
set_option maxHeartbeats 1400000
variable {ι : Type} {X Y Z W : ι → Int} {x y u v d s t : Int}

def left (x : Int) := if x ≥ 132 then (2:Int) else if x ≥ 131 then 1 else 0
def right (y : Int) := if y ≥ 131 then (2:Int) else if y ≥ 82 then 1 else 0

def compatible (a b u : Int) : Prop := 2 ≤ a+b ∧ (u=0 ∨ a=2 ∨ b=2)
def lane (x y u v d : Int) : Prop :=
  PinsIn x y u v d ∧ ClosedIn x y u v

theorem lane_iff (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    lane x y u v d ↔ 52 ≤ x ∧ 52 ≤ y ∧ compatible (left x) (right y) u ∧
      u ≤ x+33 ∧ v ≤ y+34 ∧ d ≤ Latest u v := by
  rw [lane,Entry.both_iff hu hv hd]
  unfold width compatible left right
  generalize Latest u v = z
  repeat' split
  all_goals omega

def request (s t u v d : Int) := 0 ≤ u ∧ u ≤ s ∧ 0 ≤ v ∧ v ≤ t ∧ 0 ≤ d
def pass (X Y : ι → Int) (u v d : Int) := ∀ i, lane (X i) (Y i) u v d
def live (X : ι → Int) := ∀ i, 52 ≤ X i
def ceiling (X : ι → Int) (a r : Int) := ∀ i, r ≤ X i + a

theorem pass_iff [Nonempty ι] (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    pass X Y u v d ↔ live X ∧ live Y ∧ (∀ i, compatible (left (X i)) (right (Y i)) u)
          ∧ ceiling X 33 u ∧ ceiling Y 34 v ∧ d ≤ Latest u v := by
  unfold pass
  simp only [lane_iff hu hv hd]
  constructor
  · intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    exact ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,
      fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2.1, (h j).2.2.2.2.2⟩
  · rintro ⟨a,b,c,e,f,g⟩ i
    exact ⟨a i,b i,c i,e i,f i,g⟩

def agree (s k : Int) (X Z : ι → Int) :=
  ∀ u, 0 ≤ u → u ≤ s → (ceiling X k u ↔ ceiling Z k u)

/-- The code only compares live rows. All dead rows are identified. -/
def code (r k : Int) (tag : Int → Int) (X Z : ι → Int) :=
  (live X ↔ live Z) ∧
  (live X → (∀ i, tag (X i) = tag (Z i)) ∧ agree r k X Z)

def sameI (s t : Int) (X Z : ι → Int) :=
  ∀ Y u v d, request s t u v d → (pass X Y u v d ↔ pass Z Y u v d)

def sameJ (s t : Int) (Y W : ι → Int) :=
  ∀ X u v d, request s t u v d → (pass X Y u v d ↔ pass X W u v d)

theorem cutI (hu : 0 ≤ u) :
    pass X (fun _ => 131) u 0 0 ↔ live X ∧ ceiling X 33 u := by
  have h : ∀ x, lane x 131 u 0 0 ↔ 52 ≤ x ∧ u ≤ x+33 := by
    intro a
    rw [lane_iff hu (by decide) (by decide)]
    unfold compatible left right Latest
    repeat' split
    all_goals omega
  unfold pass live ceiling
  simp only [h,forall_and]

theorem cutJ (hv : 0 ≤ v) :
    pass (fun _ => 132) Y 0 v 0 ↔ live Y ∧ ceiling Y 34 v := by
  have h : ∀ y, lane 132 y 0 v 0 ↔ 52 ≤ y ∧ v ≤ y+34 := by
    intro a
    rw [lane_iff (by decide) hv (by decide)]
    unfold compatible left right Latest
    repeat' split
    all_goals omega
  unfold pass live ceiling
  simp only [h,forall_and]

theorem zero (l : live X) (k : Int) (p : 0 ≤ k) : ceiling X k 0 := by
  intro i
  have g := l i
  omega

noncomputable def test (i : ι) (x y : Int) (j : ι) : Int :=
  by classical exact if j=i then x else y

theorem pointI (h : live X) (i : ι) (q : 52 ≤ y) :
    pass X (test i y 131) 0 0 0 ↔ 2 ≤ left (X i) + right y := by
  classical
  have z (j : ι) :
      lane (X j) (test i y 131 j) 0 0 0 ↔ 2 ≤ left (X j) + right (test i y 131 j) := by
    have a := h j
    rw [lane_iff (by decide) (by decide) (by decide)]
    unfold compatible Latest test
    split <;> omega
  unfold pass
  simp only [z]
  constructor
  · intro f; simpa [test] using f i
  · intro r j
    by_cases a : j=i
    · simpa [test,a] using r
    · simp only [test,ite_eq_right a]
      unfold left right
      repeat' split
      all_goals omega

theorem pointJ (h : live Y) (i : ι) (q : 52 ≤ x) :
    pass (test i x 132) Y 0 0 0 ↔ 2 ≤ left x + right (Y i) := by
  classical
  have z (j : ι) :
      lane (test i x 132 j) (Y j) 0 0 0 ↔ 2 ≤ left (test i x 132 j) + right (Y j) := by
    have a := h j
    rw [lane_iff (by decide) (by decide) (by decide)]
    unfold compatible Latest test
    split <;> omega
  unfold pass
  simp only [z]
  constructor
  · intro f; simpa [test] using f i
  · intro r j
    by_cases a : j=i
    · simpa [test,a] using r
    · simp only [test,ite_eq_right a]
      unfold left right
      repeat' split
      all_goals omega

theorem left_range (x : Int) : 0 ≤ left x ∧ left x ≤ 2 := by
  unfold left; split <;> try split
  all_goals omega

theorem right_range (y : Int) : 0 ≤ right y ∧ right y ≤ 2 := by
  unfold right; split <;> try split
  all_goals omega

theorem sameI_iff [Nonempty ι] (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sameI s t X Z ↔ code s 33 left X Z := by
  constructor
  · intro h
    have q : request s t 0 0 0 := by unfold request; omega
    have z := h (fun _ => 131) 0 0 0 q
    rw [cutI (by decide),cutI (by decide)] at z
    have a : live X ↔ live Z :=
      ⟨fun m => (z.mp ⟨m,zero m 33 (by decide)⟩).1,
       fun m => (z.mpr ⟨m,zero m 33 (by decide)⟩).1⟩
    refine ⟨a,?_⟩
    intro l
    have r := a.mp l
    constructor
    · intro i
      have e := h (test i 52 131) 0 0 0 q
      have f := h (test i 82 131) 0 0 0 q
      rw [pointI l i (by decide),pointI r i (by decide),show right 52 = 0 by decide] at e
      rw [pointI l i (by decide),pointI r i (by decide),show right 82 = 1 by decide] at f
      have x := left_range (X i)
      have y := left_range (Z i)
      omega
    · intro u hu hsu
      have k := h (fun _ => 131) u 0 0 (by unfold request; omega)
      rw [cutI hu,cutI hu] at k
      exact ⟨fun w => (k.mp ⟨l,w⟩).2,fun w => (k.mpr ⟨r,w⟩).2⟩
  · rintro ⟨a,b⟩ Y u v d ⟨hu,hsu,hv,_,hd⟩
    rw [pass_iff hu hv hd,pass_iff hu hv hd]
    by_cases x : live X
    · obtain ⟨e,f⟩ := b x
      rw [a,f u hu hsu]
      simp only [e]
    · have z : ¬ live Z := fun h => x (a.mpr h)
      simp only [x,z,false_and]

theorem sameJ_iff [Nonempty ι] (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sameJ s t Y W ↔ code t 34 right Y W := by
  constructor
  · intro h
    have q : request s t 0 0 0 := by unfold request; omega
    have z := h (fun _ => 132) 0 0 0 q
    rw [cutJ (by decide),cutJ (by decide)] at z
    have a : live Y ↔ live W :=
      ⟨fun m => (z.mp ⟨m,zero m 34 (by decide)⟩).1,
       fun m => (z.mpr ⟨m,zero m 34 (by decide)⟩).1⟩
    refine ⟨a,?_⟩
    intro l
    have r := a.mp l
    constructor
    · intro i
      have e := h (test i 52 132) 0 0 0 q
      have f := h (test i 131 132) 0 0 0 q
      rw [pointJ l i (by decide),pointJ r i (by decide),show left 52 = 0 by decide] at e
      rw [pointJ l i (by decide),pointJ r i (by decide),show left 131 = 1 by decide] at f
      have x := right_range (Y i)
      have y := right_range (W i)
      omega
    · intro v hv htv
      have k := h (fun _ => 132) 0 v 0 (by unfold request; omega)
      rw [cutJ hv,cutJ hv] at k
      exact ⟨fun w => (k.mp ⟨l,w⟩).2,fun w => (k.mpr ⟨r,w⟩).2⟩
  · rintro ⟨a,b⟩ X u v d ⟨hu,_,hv,htv,hd⟩
    rw [pass_iff hu hv hd,pass_iff hu hv hd]
    by_cases y : live Y
    · obtain ⟨e,f⟩ := b y
      rw [a,f v hv htv]
      simp only [e]
    · have z : ¬ live W := fun h => y (a.mpr h)
      simp only [y,z,false_and]

def allowed (X Y : ι → Int) :=
  live X ∧ live Y ∧ ∀ i, 2 ≤ left (X i)+right (Y i)
def upTo (X Y : ι → Int) (u : Int) :=
  ceiling X 33 u ∧ (u=0 ∨ ∀ i, left (X i)=2 ∨ right (Y i)=2)

def sameTogether (s t : Int) (X Y Z W : ι → Int) :=
  ∀ u v d, request s t u v d → (pass X Y u v d ↔ pass Z W u v d)

def togetherCode (s t : Int) (X Y Z W : ι → Int) :=
  (allowed X Y ↔ allowed Z W) ∧
  (allowed X Y →
    (∀ u, 0 ≤ u → u ≤ s → (upTo X Y u ↔ upTo Z W u)) ∧ agree t 34 Y W)

theorem factor [Nonempty ι] (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    pass X Y u v d ↔ allowed X Y ∧ upTo X Y u ∧ ceiling Y 34 v ∧ d ≤ Latest u v := by
  rw [pass_iff hu hv hd]
  constructor
  · rintro ⟨l,m,p,r,k,f⟩
    refine ⟨⟨l,m,fun i => (p i).1⟩,⟨r,?_⟩,k,f⟩
    by_cases z : u=0
    · exact Or.inl z
    · exact Or.inr (fun i => (p i).2.resolve_left z)
  · rintro ⟨⟨l,m,p⟩,⟨r,a⟩,k,f⟩
    refine ⟨l,m,?_,r,k,f⟩
    intro i
    exact ⟨p i,a.imp id (fun g => g i)⟩

theorem sameTogether_iff [Nonempty ι] (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sameTogether s t X Y Z W ↔ togetherCode s t X Y Z W := by
  have z {P Q : ι → Int} (h : allowed P Q) : upTo P Q 0 :=
    ⟨zero h.1 33 (by decide), Or.inl rfl⟩
  have y {P Q : ι → Int} (h : allowed P Q) : ceiling Q 34 0 :=
    zero h.2.1 34 (by decide)
  constructor
  · intro h
    have g := h 0 0 0 (by unfold request; omega)
    rw [factor (by decide) (by decide) (by decide),factor (by decide) (by decide) (by decide)] at g
    have a : allowed X Y ↔ allowed Z W :=
      ⟨fun q => (g.mp ⟨q,z q,y q,by decide⟩).1,fun q => (g.mpr ⟨q,z q,y q,by decide⟩).1⟩
    refine ⟨a,?_⟩
    intro l
    have r := a.mp l
    constructor
    · intro u hu hsu
      have e := h u 0 0 (by unfold request;omega)
      rw [factor hu (by decide) (by decide),factor hu (by decide) (by decide)] at e
      have m : 0 ≤ Latest u 0 := by unfold Latest; omega
      exact ⟨fun w => (e.mp ⟨l,w,y l,m⟩).2.1,fun w => (e.mpr ⟨r,w,y r,m⟩).2.1⟩
    · intro v hv htv
      have e := h 0 v 0 (by unfold request;omega)
      rw [factor (by decide) hv (by decide),factor (by decide) hv (by decide)] at e
      have m : 0 ≤ Latest 0 v := by unfold Latest; omega
      exact ⟨fun w => (e.mp ⟨l,z l,w,m⟩).2.2.1,fun w => (e.mpr ⟨r,z r,w,m⟩).2.2.1⟩
  · rintro ⟨a,b⟩ u v d ⟨hu,qs,hv,qt,hd⟩
    rw [factor hu hv hd,factor hu hv hd]
    by_cases z' : allowed X Y
    · obtain ⟨p,q⟩ := b z'
      rw [a,p u hu qs,q v hv qt]
    · have w : ¬allowed Z W := fun r => z' (a.mpr r)
      simp only [z',w,false_and]

#print axioms lane_iff
#print axioms pass_iff
#print axioms cutI
#print axioms cutJ
#print axioms pointI
#print axioms pointJ
#print axioms sameI_iff
#print axioms sameJ_iff
#print axioms factor
#print axioms sameTogether_iff
end Separate
