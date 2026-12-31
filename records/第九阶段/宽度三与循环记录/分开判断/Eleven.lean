import Talk
namespace Eleven
open Separate Talk
set_option maxHeartbeats 1800000

abbrev Lines := Fin 4 → Int
structure Buyer where
  y : Lines
  u : Int
  v : Int
  d : Int
def valid (b : Buyer) := request 160 160 b.u b.v b.d
def answer (x : Lines) (b : Buyer) := pass x b.y b.u b.v b.d
def correct (p : Tree Lines Buyer) :=
  ∀ x b, valid b → (value x b p = true ↔ answer x b)

/- Pick a non-full subset of the four lanes, and a budget 86..160.
   There are 15*75 different diagonal instances. -/
def digit (m : Nat) (i : Fin 4) := m / 2^i.val % 2 = 1
instance (m : Nat) (i : Fin 4) : Decidable (digit m i) := by unfold digit; infer_instance
theorem digits {a b : Nat} (ha : a<16) (hb : b<16)
    (h : ∀ i, digit a i ↔ digit b i) : a=b := by
  have t : ∀ k l : Fin 16, (∀ i, digit k.val i ↔ digit l.val i) → k.val=l.val := by decide
  exact t ⟨a,ha⟩ ⟨b,hb⟩ h

abbrev Index := Fin 1125
def mask (k : Index) := k.val%15
def period (k : Index) : Int := 86 + ↑(k.val/15)
def A (k : Index) (i : Fin 4) : Int := if digit (mask k) i then 132 else period k-33
def B (k : Index) : Buyer :=
  ⟨fun i => if digit (mask k) i then 52 else 131,period k,0,0⟩

theorem small (k : Index) : ∃ i, ¬ digit (mask k) i := by
  apply Classical.byContradiction
  intro h
  have z : mask k = 15 := by
    apply digits (by unfold mask; omega) (by decide)
    intro i
    have a : digit (mask k) i := Classical.byContradiction (fun n => h ⟨i,n⟩)
    have w : ∀ i : Fin 4, digit 15 i := by decide
    exact iff_of_true a (w i)
  unfold mask at z
  omega

theorem limits (k : Index) : 86 ≤ period k ∧ period k ≤ 160 := by unfold period; omega
theorem ok (k : Index) : valid (B k) := by
  have t := limits k
  dsimp only [valid,request,B];omega

theorem diagonal (k : Index) : answer (A k) (B k) := by
  intro i
  have t := limits k
  dsimp only [A,B]
  rw [lane_iff (by omega) (by decide) (by decide)]
  unfold compatible left right Directed.Latest
  repeat' split
  all_goals omega

theorem from_cross {j k : Index} (h : answer (A j) (B k)) :
    period k ≤ period j ∧ ∀ i, digit (mask k) i → digit (mask j) i := by
  have r := limits j
  have t := limits k
  constructor
  · obtain ⟨i,n⟩ := small j
    have z := h i
    dsimp only [A,B] at z
    rw [lane_iff (by omega) (by decide) (by decide),ite_eq_right n] at z
    omega
  · intro i a
    apply Classical.byContradiction;intro b
    have z := h i
    dsimp only [A,B] at z
    rw [lane_iff (by omega) (by decide) (by decide),ite_eq_right b,ite_eq_left a] at z
    have q := z.2.2.1
    unfold compatible left right at q
    split at q <;> try split at q
    all_goals omega

theorem different {j k : Index} (h : answer (A j) (B k)) (q : answer (A k) (B j)) : j=k := by
  obtain ⟨r,t⟩ := from_cross h
  obtain ⟨w,v⟩ := from_cross q
  have a : mask j = mask k :=
    digits (by unfold mask;omega) (by unfold mask;omega) (fun i => ⟨v i,t i⟩)
  unfold mask at a
  unfold period at r w
  apply Fin.ext;omega

theorem need_eleven (p : Tree Lines Buyer) (h : correct p) : 11 ≤ height p := by
  have a : 1125 ≤ 2^height p :=
    lower p A B (fun i => (h _ _ (ok i)).mpr (diagonal i))
      (fun i j l r => different ((h _ _ (ok j)).mp l) ((h _ _ (ok i)).mp r))
  apply Classical.byContradiction; intro n
  have q := Nat.pow_le_pow_right (n:=2) (by decide) (show height p ≤ 10 by omega)
  omega

/- Matching upper bound. All formulae below are explicit integer encoders. -/
theorem four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have h : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  exact h i

def firstCap (x : Lines) := min (min (x 0) (x 1)) (min (x 2) (x 3)) + 33
theorem first_iff {x : Lines} {u : Int} : ceiling x 33 u ↔ u ≤ firstCap x := by
  unfold firstCap
  constructor
  · intro h
    have q := h 0
    have r := h 1
    have s := h 2
    have t := h 3
    omega
  · intro h i
    rcases four i with rfl|rfl|rfl|rfl <;> omega

theorem live_iff {x : Lines} : live x ↔ 85 ≤ firstCap x := by
  rw [← first_iff]
  constructor
  · intro h i;have a := h i;omega
  · intro h i;have a := h i;omega

def bounded (d : Int) (x : Lines) := ∀ i, 0 ≤ x i ∧ x i ≤ d
def sparse (x : Lines) := ∃ i, x i = 0
def trits (x : Lines) := fun i => left (x i)
def high (x : Int) := if 132 ≤ x then (1:Int) else 0
def bits (x : Lines) := fun i => high (x i)
theorem trange (x : Lines) : bounded 2 (trits x) := fun i => left_range (x i)
theorem brange (x : Lines) : bounded 1 (bits x) := by
  intro i; unfold bits high; split <;> omega

theorem tsparse {x : Lines} (h : firstCap x < 98) : sparse (trits x) := by
  apply Classical.byContradiction
  intro a
  have m : ∀ i, 131 ≤ x i := by
    intro i;apply Classical.byContradiction; intro b
    have v : trits x i =0 := by
      unfold trits left
      repeat' split
      all_goals omega
    exact a ⟨i,v⟩
  have t : ceiling x 33 98 := by intro i; have b := m i;omega
  exact (Int.not_le.mpr h) (first_iff.mp t)

theorem bsparse {x : Lines} (h : firstCap x < 160) : sparse (bits x) := by
  apply Classical.byContradiction
  intro a
  have t : ceiling x 33 160 := by
    intro i
    by_cases b : 132 ≤ x i
    · omega
    · exact False.elim (a ⟨i,by simp [bits,high,b]⟩)
  exact (Int.not_le.mpr h) (first_iff.mp t)

def encode3 (x : Lines) := x 0+3*x 1+9*x 2+27*x 3
def encode2 (x : Lines) := x 0+2*x 1+4*x 2+8*x 3
def weak (x : Lines) :=
  if x 0=0 then x 1+3*x 2+9*x 3
  else if x 1=0 then 27+(x 0-1)+2*x 2+6*x 3
  else if x 2=0 then 45+(x 0-1)+2*(x 1-1)+4*x 3
  else 57+(x 0-1)+2*(x 1-1)+4*(x 2-1)

theorem zcases {x : Lines} (q : sparse x) :
    x 0=0 ∨ x 1=0 ∨ x 2=0 ∨ x 3=0 := by
  obtain ⟨i,e⟩ := q
  rcases four i with rfl|rfl|rfl|rfl <;> omega
theorem span3 {x : Lines} (p : bounded 2 x) : 0 ≤ encode3 x ∧ encode3 x ≤ 80 := by
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  unfold encode3;omega
theorem span2 {x : Lines} (p : bounded 1 x) : 0 ≤ encode2 x ∧ encode2 x ≤ 15 := by
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  unfold encode2;omega
theorem spanW {x : Lines} (p : bounded 2 x) : 0 ≤ weak x ∧ weak x ≤ 64 := by
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  unfold weak;repeat' split
  all_goals omega
theorem top2 {x : Lines} (p : bounded 1 x) (q : sparse x) : encode2 x ≤ 14 := by
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  have r := zcases q
  unfold encode2;omega

private theorem ext4 {x y : Lines} (h : x 0=y 0 ∧ x 1=y 1 ∧ x 2=y 2 ∧ x 3=y 3) :
    x=y := by
  funext i
  rcases four i with rfl|rfl|rfl|rfl <;> omega

theorem uniq3 {x y : Lines} (p : bounded 2 x) (q : bounded 2 y) (e : encode3 x=encode3 y) :
    x=y := by
  apply ext4
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  have f := q 0; have g := q 1; have h := q 2; have j := q 3
  unfold encode3 at e
  have w : x 3=y 3 := by omega
  have t : x 2=y 2 := by omega
  omega

theorem uniq2 {x y : Lines} (p : bounded 1 x) (q : bounded 1 y) (e : encode2 x=encode2 y) :
    x=y := by
  apply ext4
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  have f := q 0; have g := q 1; have h := q 2; have j := q 3
  unfold encode2 at e
  have w : x 3=y 3 := by omega
  have t : x 2=y 2 := by omega
  omega

theorem uniqW {x y : Lines} (p : bounded 2 x) (q : bounded 2 y)
    (r : sparse x) (s : sparse y) (e : weak x=weak y) : x=y := by
  apply ext4
  have a := p 0; have b := p 1; have c := p 2; have d := p 3
  have f := q 0; have g := q 1; have h := q 2; have j := q 3
  have l := zcases r;have m := zcases s
  unfold weak at e
  repeat' split at e
  all_goals
    have w : x 3=y 3 := by omega
    have t : x 2=y 2 := by omega
    omega

def early (x : Lines) :=
  if firstCap x<85 then (0:Int)
  else if firstCap x<98 then 82+65*(firstCap x-85)+weak (trits x)
  else 1+encode3 (trits x)
def late (x : Lines) :=
  if firstCap x<99 then (0:Int)
  else if firstCap x<160 then 17+15*(firstCap x-99)+encode2 (bits x)
  else 1+encode2 (bits x)
theorem early_bound (x : Lines) : 0 ≤ early x ∧ early x ≤ 926 := by
  have a := span3 (trange x); have b := spanW (trange x)
  unfold early
  repeat' split
  all_goals omega
theorem late_bound (x : Lines) : 0 ≤ late x ∧ late x ≤ 931 := by
  have a := span2 (brange x); have b := fun t => top2 (brange x) (bsparse t)
  by_cases h : firstCap x < 160
  · have q := b h; unfold late; repeat' split
    all_goals omega
  · unfold late;repeat' split
    all_goals omega

theorem early_decode {x z : Lines} (e : early x=early z) :
    (firstCap x<85 ∧ firstCap z<85) ∨
    (85 ≤ firstCap x ∧ 85 ≤ firstCap z ∧ trits x=trits z ∧
        min 98 (firstCap x) = min 98 (firstCap z)) := by
  have a := span3 (trange x); have b := spanW (trange x)
  have c := span3 (trange z); have d := spanW (trange z)
  have l : firstCap x<98 → firstCap z<98 → weak (trits x)=weak (trits z) →
      trits x=trits z := fun h k => uniqW (trange x) (trange z) (tsparse h) (tsparse k)
  have r := uniq3 (trange x) (trange z)
  unfold early at e
  repeat' split at e
  all_goals first
    | omega
    | exact Or.inr ⟨by omega,by omega,l (by omega) (by omega) (by omega),by omega⟩
    | exact Or.inr ⟨by omega,by omega,r (by omega),by omega⟩

theorem late_decode {x z : Lines} (e : late x=late z) :
    (firstCap x<99 ∧ firstCap z<99) ∨
    (99 ≤ firstCap x ∧ 99 ≤ firstCap z ∧ bits x=bits z ∧
        min 160 (firstCap x) = min 160 (firstCap z)) := by
  have a := span2 (brange x); have b := span2 (brange z)
  have p : encode2 (bits x) ≤ 14 ∨ 160 ≤ firstCap x := by
    by_cases h : firstCap x<160
    · exact Or.inl (top2 (brange x) (bsparse h))
    · exact Or.inr (by omega)
  have q : encode2 (bits z) ≤ 14 ∨ 160 ≤ firstCap z := by
    by_cases h : firstCap z<160
    · exact Or.inl (top2 (brange z) (bsparse h))
    · exact Or.inr (by omega)
  have l := uniq2 (brange x) (brange z)
  unfold late at e
  repeat' split at e
  all_goals first
    | omega
    | exact Or.inr ⟨by omega,by omega,l (by omega),by omega⟩

theorem early_suff {x z : Lines} (e : early x=early z) :
    sameI 98 160 x z := by
  rw [sameI_iff (by decide) (by decide)]
  unfold code
  rw [live_iff,live_iff]
  rcases early_decode e with a|⟨l,m,k,y⟩
  · exact ⟨by omega,fun h => by omega⟩
  · refine ⟨by omega,fun _ => ⟨fun i => congrFun k i,?_⟩⟩
    intro u _ hu;rw [first_iff,first_iff];omega

theorem positive {x y u : Int} (h : 0 < u) :
    compatible (left x) (right y) u ↔ high x=1 ∨ right y=2 := by
  have a := right_range y
  unfold compatible left high
  repeat' split
  all_goals omega

theorem late_suff {x z : Lines} {b : Buyer} (q : valid b) (hu : 98 < b.u)
    (e : late x=late z) : answer x b ↔ answer z b := by
  obtain ⟨r,s,t,_,h⟩ := q
  unfold answer
  rw [pass_iff r t h,pass_iff r t h,live_iff (x:=x),live_iff (x:=z),first_iff,first_iff]
  rcases late_decode e with a|⟨l,m,k,y⟩
  · have p : ¬ b.u ≤ firstCap x := by omega
    have n : ¬ b.u ≤ firstCap z := by omega
    simp only [p,n,false_and,and_false]
  · have p : b.u ≤ firstCap x ↔ b.u ≤ firstCap z := by omega
    have n : 85 ≤ firstCap x ↔ 85 ≤ firstCap z := by omega
    have w : ∀ i, high (x i)=high (z i) := fun i => congrFun k i
    rw [p,n]
    simp only [positive (by omega : 0 < b.u),w]

/-- The formal decoder may take any representative of a code. The companion
    implementation uses a bounded table and needs no search over widths. -/
noncomputable def respond (enc : Lines → Int) (m : Nat) (b : Buyer) : Bool := by
  classical exact decide (∃ x, (enc x).toNat=m ∧ answer x b)

noncomputable def report (enc : Lines → Int) :=
  send 10 (fun x => (enc x).toNat) (respond enc)
noncomputable def strategy : Tree Lines Buyer :=
  .askR (fun b => decide (98 < b.u)) (report early) (report late)

theorem decode {enc : Lines → Int} {b : Buyer}
    (bound : ∀ x, 0 ≤ enc x ∧ enc x<1024)
    (sound : ∀ x z, enc x=enc z → (answer x b ↔ answer z b)) (x : Lines) :
    value x b (report enc)=true ↔ answer x b := by
  have t := bound x
  have h : (enc x).toNat < 2^10 := by omega
  unfold report
  rw [eval_send _ _ _ x b h]
  simp only [respond,decide_eq_true_eq]
  constructor
  · rintro ⟨z,e,k⟩
    have r := bound z
    exact (sound z x (by omega)).mp k
  · intro k; exact ⟨x,rfl,k⟩

theorem strategy_ok : correct strategy := by
  intro x b v
  rw [strategy,value]
  split
  · rename_i t
    rw [decide_eq_true_eq] at t
    exact decode (fun y => by have f := late_bound y;omega) (fun _ _ => late_suff v t) x
  · rename_i t
    have m : b.u ≤ 98 := by simp only [decide_eq_true_eq] at t;omega
    have q : request 98 160 b.u b.v b.d := ⟨v.1,m,v.2.2⟩
    exact decode (fun y => by have f := early_bound y;omega)
      (fun _ _ z => early_suff z b.y b.u b.v b.d q) x

theorem strategy_size : height strategy = 11 := by
  unfold strategy report
  rw [height,height_send,height_send]
  decide

theorem exact_cost :
    (∃ p, correct p ∧ height p=11) ∧ (∀ p, correct p → 11 ≤ height p) :=
  ⟨⟨strategy,strategy_ok,strategy_size⟩,need_eleven⟩

#print axioms Talk.cross
#print axioms Talk.lower
#print axioms Talk.eval_send
#print axioms diagonal
#print axioms different
#print axioms need_eleven
#print axioms early_bound
#print axioms late_bound
#print axioms early_suff
#print axioms late_suff
#print axioms strategy_ok
#print axioms exact_cost
end Eleven
