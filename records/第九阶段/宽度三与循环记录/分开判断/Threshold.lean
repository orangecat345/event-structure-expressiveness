import Talk
/- Every nonempty residual query is coordinatewise dominance by one vector.
   This eliminates widths and all pulse paths at the communication boundary. -/
namespace Threshold
open Separate Directed Talk
set_option maxHeartbeats 1500000

variable {ι : Type} {X Y : ι → Int} {u v d x y : Int}

def require (u y : Int) : Int :=
  if u=0 then (if 131 ≤ y then 52 else if 82 ≤ y then 131 else 132)
  else max (u-33) (if 131 ≤ y then 52 else 132)

def possible (Y : ι → Int) (u v d : Int) :=
  live Y ∧ ceiling Y 34 v ∧ d ≤ Latest u v
def above (X T : ι → Int) := ∀ i, T i ≤ X i

theorem reduce_one (hu : 0 ≤ u) :
    require u y ≤ x ↔ 52 ≤ x ∧ compatible (left x) (right y) u ∧ u ≤ x+33 := by
  unfold require compatible left right
  repeat' split
  all_goals omega

theorem reduction [Nonempty ι] (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    pass X Y u v d ↔ possible Y u v d ∧ above X (fun i => require u (Y i)) := by
  rw [pass_iff hu hv hd]
  unfold above
  simp only [reduce_one hu]
  constructor
  · rintro ⟨a,b,c,l,m,r⟩
    exact ⟨⟨b,m,r⟩,fun i => ⟨a i,c i,l i⟩⟩
  · rintro ⟨⟨b,m,r⟩,z⟩
    exact ⟨fun i => (z i).1,b,fun i => (z i).2.1,fun i => (z i).2.2,m,r⟩

def tri (T : ι → Int) := ∀ i, T i=52 ∨ T i=131 ∨ T i=132
def band (T : ι → Int) (p : Int) :=
  53 ≤ p ∧ p ≤ 127 ∧ (∃ i, T i=p) ∧ ∀ i, T i=p ∨ T i=132
def family (T : ι → Int) := tri T ∨ ∃ p, band T p

theorem into_family (Y : ι → Int) (hu : 0 ≤ u) (z : u ≤ 160) :
    family (fun i => require u (Y i)) := by
  by_cases b : u ≤ 85
  · left;intro i
    dsimp only [require]
    repeat' split
    all_goals omega
  by_cases h : ∃ i, 131 ≤ Y i
  · obtain ⟨i,r⟩ := h
    refine Or.inr ⟨u-33,by omega,by omega,⟨i,?_⟩,?_⟩
    · simp only [require,ite_eq_right (show u≠0 by omega),ite_eq_left r]; omega
    · intro j
      dsimp only [require]
      repeat' split
      all_goals omega
  · left;intro i
    have q : ¬ 131 ≤ Y i := fun w => h ⟨i,w⟩
    dsimp only [require]
    repeat' split
    all_goals omega

structure Query (ι : Type) where
  Y : ι → Int
  u : Int
  v : Int
  d : Int

def valid (q : Query ι) := request 160 160 q.u q.v q.d
def ask (X : ι → Int) (q : Query ι) := pass X q.Y q.u q.v q.d
def realizes (T : ι → Int) (q : Query ι) :=
  valid q ∧ ∀ X, ask X q ↔ above X T

theorem realizes_all [Nonempty ι] (T : ι → Int) (f : family T) :
    ∃ q, realizes T q := by
  have base {Y : ι → Int} {u : Int} (g : live Y) (r : 0 ≤ u) (l : u ≤ 160)
      (z : ∀ i, require u (Y i) = T i) :
      realizes T ⟨Y,u,0,0⟩ := by
    refine ⟨by dsimp [valid,request];omega,?_⟩
    intro X
    dsimp only [ask]
    rw [reduction r (by decide) (by decide)]
    have y : possible Y u 0 0 := ⟨g,zero g 34 (by decide),by unfold Latest;omega⟩
    simp only [y,true_and,z]
  rcases f with t|⟨p,l,h,_,m⟩
  · let Y := fun i => if T i=52 then (131:Int) else if T i=131 then 82 else 52
    refine ⟨⟨Y,0,0,0⟩,base ?_ (by decide) (by decide) ?_⟩
    · intro i; dsimp only [Y]; repeat' split
      all_goals omega
    · intro i; have a := t i
      dsimp only [require,Y]
      repeat' split
      all_goals omega
  · let Y := fun i => if T i=132 then (52:Int) else 131
    refine ⟨⟨Y,p+33,0,0⟩,base ?_ (by omega) (by omega) ?_⟩
    · intro i; dsimp only [Y]; split <;> omega
    · intro i; have a := m i
      dsimp only [require,Y]
      repeat' split
      all_goals omega

def correct (p : Tree (ι → Int) (Query ι)) :=
  ∀ x b, valid b → (value x b p=true ↔ ask x b)

theorem above_floor {T : ι → Int} (h : family T) (i : ι) : 52 ≤ T i := by
  rcases h with t|⟨p,l,_,_,m⟩
  · have := t i;omega
  · have := m i;omega

theorem count_columns [Nonempty ι] {n : Nat} (t : Fin n → ι → Int)
    (allowed : ∀ i, family (t i)) (inj : ∀ i j, t i=t j → i=j)
    (p : Tree (ι → Int) (Query ι)) (h : correct p) :
    n+1 ≤ 2^height p := by
  classical
  let q (i : Fin n) := Classical.choose (realizes_all (t i) (allowed i))
  have r (i : Fin n) : realizes (t i) (q i) :=
    Classical.choose_spec (realizes_all (t i) (allowed i))
  let base := (fun _ : ι => (52:Int))
  have z : family base := .inl (fun _ => .inl rfl)
  obtain ⟨b,bv,bq⟩ := realizes_all base z
  let dead := (fun _ : ι => (1:Int))
  let diag (i : Fin n) := exitNo (t i) (q i) p
  have yes (i : Fin n) : value (t i) (q i) p=true :=
    (h _ _ (r i).1).mpr (((r i).2 _).mpr (fun _ => Int.le_refl _))
  have mix (i j : Fin n) (e : diag i=diag j) : above (t i) (t j) :=
    ((r j).2 _).mp ((h _ _ (r j).1).mp ((cross p _ _ _ _ e).trans (yes j)))
  have off (i : Fin n) : diag i ≠ exitNo dead b p := by
    intro e
    have u : value (t i) b p=true :=
      (h _ _ bv).mpr ((bq _).mpr (fun j => above_floor (allowed i) j))
    have f := (bq dead).mp ((h _ _ bv).mp ((cross p _ _ _ _ e).symm.trans u))
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    exact (by decide : ¬ (52:Int) ≤ 1) (f j)
  let f := Fin.cases (motive:=fun _ : Fin (n+1) => Nat) (exitNo dead b p) diag
  apply Nat.le_trans _ (upper p)
  apply count f
  · intro i
    cases i using Fin.cases
    · exact place p dead b
    · exact place p _ _
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro e
    · rfl
    · exact False.elim (off _ e.symm)
    · exact False.elim (off _ e)
    · rename_i i j
      have a := mix i j e;have c := mix j i e.symm
      have v : t i=t j := funext (fun k => Int.le_antisymm (c k) (a k))
      rw [inj i j v]
#print axioms reduce_one
#print axioms reduction
#print axioms into_family
#print axioms realizes_all
#print axioms count_columns
end Threshold

namespace Threshold
set_option maxHeartbeats 1500000
variable {b i j n : Nat}

def digit (b i k : Nat) := i / b^k % b

theorem shift (b i k : Nat) : digit b i (k+1)=digit b (i/b) k := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem recoverDigits (hb : 1<b) (ai : i<b^n) (aj : j<b^n)
    (same : ∀ k : Fin n, digit b i k.val=digit b j k.val) : i=j := by
  induction n generalizing i j with
  | zero => simp only [Nat.pow_zero] at ai aj;omega
  | succ n ih =>
    rw [Nat.pow_succ] at ai aj
    have a := same 0
    simp [digit] at a
    have less := Nat.div_lt_iff_lt_mul (k:=b) (x:=i) (y:=b^n) (by omega)
    have more := Nat.div_lt_iff_lt_mul (k:=b) (x:=j) (y:=b^n) (by omega)
    have t : i/b=j/b := by
      apply ih (less.mpr ai) (more.mpr aj)
      intro k
      rw [← shift,← shift]
      exact same k.succ
    have p := Nat.div_add_mod i b
    have q := Nat.div_add_mod j b
    rw [a,t] at p
    omega

theorem all_ones (ai : i<2^n) (s : ∀ k : Fin n, digit 2 i k.val=1) :
    i+1=2^n := by
  induction n generalizing i with
  | zero => simp at ai; omega
  | succ n ih =>
    rw [Nat.pow_succ] at ai ⊢
    have a := s 0
    simp [digit] at a
    have t : i/2+1=2^n := by
      apply ih ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr ai)
      intro k;rw [← shift];exact s k.succ
    omega

def plain (i k : Nat) : Int :=
  if digit 3 i k=0 then 52 else if digit 3 i k=1 then 131 else 132
def high (n i : Nat) := (53:Int)+↑(i/(2^n-1))
def mixed (n i k : Nat) :=
  if digit 2 (i%(2^n-1)) k=0 then high n i else (132:Int)

theorem recoverPlain (ai : i<3^n) (aj : j<3^n)
    (e : ∀ k : Fin n, plain i k.val=plain j k.val) : i=j := by
  apply recoverDigits (by decide : 1<3) ai aj
  intro k
  have r := e k
  have a : digit 3 i k.val < 3 := Nat.mod_lt _ (by decide)
  have d : digit 3 j k.val < 3 := Nat.mod_lt _ (by decide)
  unfold plain at r
  repeat' split at r
  all_goals omega

theorem mixed_band (hn : n>0) (ai : i<75*(2^n-1)) :
    band (fun k : Fin n => mixed n i k.val) (high n i) := by
  have p := Nat.one_lt_two_pow (n:=n) (by omega)
  have q : 0<2^n-1 := by omega
  have t := (Nat.div_lt_iff_lt_mul q).mpr ai
  have lo : (0:Int) ≤ ↑(i/(2^n-1)) := Int.natCast_nonneg _
  have hi : (↑(i/(2^n-1)):Int) < 75 := Int.ofNat_lt.mpr t
  refine ⟨by unfold high;omega,by unfold high;omega,?_,?_⟩
  · apply Classical.byContradiction
    intro w
    have r := Nat.mod_lt i q
    have s : i%(2^n-1)+1=2^n := by
      apply all_ones (by omega)
      intro k
      have a : digit 2 (i%(2^n-1)) k.val<2 := Nat.mod_lt _ (by decide)
      have d : digit 2 (i%(2^n-1)) k.val≠0 :=
        fun h => w ⟨k,by simp [mixed,h]⟩
      omega
    omega
  · intro k;dsimp only [mixed];split <;> simp

theorem recoverMixed (hn : n>0) (ai : i<75*(2^n-1)) (aj : j<75*(2^n-1))
    (e : ∀ k : Fin n, mixed n i k.val=mixed n j k.val) : i=j := by
  obtain ⟨_,r,⟨k,d⟩,_⟩ := mixed_band hn ai
  obtain ⟨_,s,_,_⟩ := mixed_band hn aj
  have a := e k
  dsimp only at d
  rw [d] at a
  have v : high n i=high n j := by
    unfold mixed at a
    split at a <;> omega
  have p := Nat.one_lt_two_pow (n:=n) (by omega)
  have q : 0<2^n-1 := by omega
  have w := Nat.mod_lt i q
  have z := Nat.mod_lt j q
  have m : i%(2^n-1)=j%(2^n-1) := by
    apply recoverDigits (n:=n) (by decide : 1<2) (by omega) (by omega)
    intro l
    have b := e l
    have a1 : digit 2 (i%(2^n-1)) l.val<2 := Nat.mod_lt _ (by decide)
    have a2 : digit 2 (j%(2^n-1)) l.val<2 := Nat.mod_lt _ (by decide)
    unfold mixed at b
    repeat' split at b
    all_goals omega
  unfold high at v
  have same : i/(2^n-1)=j/(2^n-1) := by omega
  have l := Nat.div_add_mod i (2^n-1)
  rw [m,same] at l
  exact l.symm.trans (Nat.div_add_mod _ _)

theorem disjoint (hn : n>0) (ai : i<75*(2^n-1))
    (e : ∀ k : Fin n, plain j k.val=mixed n i k.val) : False := by
  obtain ⟨r,s,⟨k,d⟩,_⟩ := mixed_band hn ai
  have a := e k
  dsimp only at d
  rw [d] at a
  unfold plain at a
  repeat' split at a
  all_goals omega

def total (n : Nat) := 3^n+75*(2^n-1)
def vector (n j : Nat) (k : Fin n) :=
  if j<3^n then plain j k.val else mixed n (j-3^n) k.val

theorem vectors (hn : n>0) (i : Fin (total n)) : family (vector n i.val) := by
  have q := i.isLt
  unfold total at q
  by_cases r : i.val<3^n
  · left
    intro k
    simp only [vector,ite_eq_left r,plain]
    repeat' split
    all_goals simp
  · refine Or.inr ⟨high n (i.val-3^n),?_⟩
    have t : vector n i.val=(fun k : Fin n => mixed n (i.val-3^n) k.val) := by
      funext k; simp [vector,r]
    rw [t]
    exact mixed_band hn (by omega)

theorem inject (hn : n>0) (i j : Fin (total n)) (e : vector n i.val=vector n j.val) :
    i=j := by
  have q := i.isLt;have w := j.isLt;unfold total at q w
  apply Fin.ext
  by_cases a : i.val<3^n <;> by_cases b : j.val<3^n
  · exact recoverPlain a b (fun k => by simpa [vector,a,b] using congrFun e k)
  · exact False.elim (disjoint (i:=j.val-3^n) (j:=i.val) hn (by omega)
      (fun k => by simpa [vector,a,b] using congrFun e k))
  · exact False.elim (disjoint (i:=i.val-3^n) (j:=j.val) hn (by omega)
      (fun k => by simpa [vector,a,b] using congrFun e.symm k))
  · have f := recoverMixed (i:=i.val-3^n) (j:=j.val-3^n) hn (by omega) (by omega)
      (fun k => by simpa [vector,a,b] using congrFun e k)
    omega

theorem all_lower (hn : n>0) (p : Talk.Tree (Fin n → Int) (Query (Fin n)))
    (h : correct p) : 3^n + 75*(2^n-1) + 1 ≤ 2^Talk.height p := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact count_columns (fun i : Fin (total n) => vector n i.val)
    (vectors hn) (inject hn) p h

#print axioms recoverDigits
#print axioms vectors
#print axioms inject
#print axioms all_lower
end Threshold
