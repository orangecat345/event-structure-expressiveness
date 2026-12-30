import ReadReturn
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

def base (D : Device e M) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide ((D.pins (.input i)).length=2))
theorem listed (D : Device e M) : i ∈ base D ↔ Good D i := by
  simp [base,Good,Tiny,List.mem_finRange]

theorem baseND (D : Device e M) : (base D).Nodup :=
  (List.nodup_finRange _).filter _

def Bonus (D : Device e M) :=
  (∀ i, e i=true) ∨ (Tiny D .back ∧ ∃ i, ¬Good D i)

def Score (D : Device e M) :=
  (base D).length+1 ≤ (D.pins .post).length ∧
  (Bonus D → (base D).length+2 ≤ (D.pins .post).length)

theorem countMapped (f : Fin n → Fin m) (r : Fin m) (hr : r ∈ D.pins .post)
    (fit : ∀ i, Good D i → f i ∈ D.pins .post)
    (inj : ∀ i j, Good D i → Good D j → i≠j → f i≠f j)
    (off : ∀ i, Good D i → r≠f i)
    (extra : Bonus D → ∃ z ∈ D.pins .post, z≠r ∧ ∀ i, Good D i → z≠f i) :
    Score D := by
  have nd : ((base D).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb h =>
      inj a b ((listed D).mp ha) ((listed D).mp hb) h) (baseND D)
  have miss : ∀ z, (∀ i, Good D i → z≠f i) → z ∉ (base D).map f := by
    rintro z neq hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    exact neq w ((listed D).mp hw) rfl
  have first := List.nodup_cons.mpr ⟨miss r off,nd⟩
  have sub : r :: (base D).map f ⊆ D.pins .post := by
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · exact h.symm ▸ hr
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h
    exact fit w ((listed D).mp hw)
  constructor
  · simpa using first.length_le_of_subset sub
  · intro e'
    obtain ⟨z,hz,dr,df⟩:=extra e'
    have zz : (z :: r :: (base D).map f).Nodup :=
      List.nodup_cons.mpr ⟨by simp [dr,miss z df],first⟩
    simpa using zz.length_le_of_subset (List.cons_subset.mpr ⟨hz,sub⟩)

theorem earlyExtra (l : IsEarly D i) (all : ∀ j, e j=true) :
    ∃ z ∈ D.pins .post, z ∉ D.pins (.input i) ∧
      ∀ j, Good D j → z≠(byLast D j).w := by
  obtain ⟨x,hx⟩:= M.anyWait (List.finRange n) List.mem_finRange
    (fun _ => true) (fun a _ => all a)
  have hy : M.live full (M.update x .back) := M.move (a:=.back) hx rfl
  have ed:= D.step (j:=.back) hx rfl
  have zf := pin D .post ed (by
    have no : D.gate .post x=false := by simpa [Enabled] using D.right hx .post
    rw [no,(D.right hy .post).mpr postOK]; decide)
  have avoid : ∀ j, Good D j → D.dir x .back ∉ D.pins (.input j) := by
    intro j gd
    apply changed D _ ((byLast D j).earlyXor (all j) gd) ed
    have no : D.gate (.input j) x=false := by
      simpa [Enabled] using D.right hx (.input j)
    have no' : D.gate (.input j) (M.update x .back)=false := by
      simpa [Enabled,full,free] using D.right hy (.input j)
    rw [no,no']
  exact ⟨_,zf,avoid i l.1,fun j k eq => avoid j k (eq.symm ▸ (byLast D j).wi)⟩

theorem lastSeparate (l : Good D i) (sb : Tiny D .back) (ne : i≠j) :
    (byLast D i).w≠(byLast D j).w := by
  cases h : e i with
  | false => exact exclusive (byLast D i) (byLast D j) ⟨l,h⟩ sb ne
  | true => exact fun eq => apartEarly (byLast D j) ⟨l,h⟩ ne (eq ▸ (byLast D i).wi)

theorem lateCollision (g : Gap D) (t : Last D i) (v : Last D j)
    (l : IsLate D i) (k : IsLate D j) (ne : i≠j) (eq : t.w=v.w) :
    t.w=g.a ∧ t.gap.r=g.p j := by
  have h : t.w=g.a := by
    rcases latePins g l _ t.wi with h|h
    · exact h
    rw [eq] at h
    rcases latePins g k _ v.wi with s|s
    · exact eq.trans s
    · exact False.elim (ne (g.pp (h.symm.trans s)))
  exact ⟨h,shared g t k ne.symm (agreeA g l k ne t.gap) h⟩

theorem withEarly (l : IsEarly D i) : Score D := by
  let t:=byLast D i
  have sn:=t.earlyXor l.2 l.1
  have safe : ∀ j, Good D j → t.gap.r ≠ (byLast D j).w := by
    intro j _
    by_cases h : i=j
    · subst j; exact t.wr.symm
    · exact fun eq => apartEarly (byLast D j) l h (eq ▸ t.gap.ri l.2)
  apply countMapped (fun j => (byLast D j).w) t.gap.r t.gap.rf (fun j _ => (byLast D j).wf) _ safe
  · intro h
    rcases h with all|⟨sb,j,bad⟩
    · obtain ⟨z,hz,nr,nw⟩:=earlyExtra l all
      exact ⟨z,hz,fun eq => nr (eq.symm ▸ t.gap.ri l.2),nw⟩
    · have ne : i≠j := by intro eq;exact bad (eq ▸ l.1)
      refine ⟨_,(byLast D j).wf,fun eq => apartEarly (byLast D j) l ne (eq.symm ▸ t.gap.ri l.2),?_⟩
      intro a ga
      exact (lastSeparate (j:=j) ga sb (fun h => bad (h ▸ ga))).symm
  · intro a b ga gb ne eq
    cases ea : e a with
    | true => exact apartEarly (byLast D b) ⟨ga,ea⟩ ne (eq ▸ (byLast D a).wi)
    | false =>
      cases eb : e b with
      | true => exact apartEarly (byLast D a) ⟨gb,eb⟩ ne.symm (eq.symm ▸ (byLast D b).wi)
      | false =>
        have cr := lateCollision t.gap (byLast D a) (byLast D b)
          ⟨ga,ea⟩ ⟨gb,eb⟩ ne eq
        have ib : i≠b := fun h => Bool.false_ne_true (eb.symm.trans (h ▸ l.2))
        exact changed D _ sn (t.gap.hi b) ((t.gap.he i).trans (t.gap.fj ib).symm)
          (cr.2 ▸ (byLast D a).gap.ri l.2)

end WM.Read
#print axioms WM.Read.withEarly
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

variable (g : Gap D) (t : Last D i) (v : Last D j)

/-- If the final direction is shared, all other late binary
    tests must also use a shared final direction. -/
theorem otherShared (l : IsLate D i) (k : IsLate D j) (ne : i≠j)
    (wa : t.w=g.a) : v.w=g.a := by
  rcases latePins g k _ v.wi with h|h
  · exact h
  have sens:=diagLate g v k (agreeA g l k ne _) h
  have rp:=shared g t k ne.symm (agreeA g l k ne _) wa
  exact False.elim (changed D _ sens t.gap.ub ((t.gap.ui _).trans
    ((t.gap.bi _).trans k.2).symm) (rp.symm ▸ g.pi j))

theorem noEarly (l : IsLate D i) (h : ∀ j, Good D j → e j=false) :
    Score D := by
  let x:=byLast D i
  have notAll : ¬∀ j, e j=true := fun w => Bool.false_ne_true (l.2.symm.trans (w i))
  by_cases sharedEdge : ∃ a b, IsLate D a ∧ IsLate D b ∧ a≠b ∧ (byLast D a).w=x.gap.a
  · obtain ⟨a,b,la,lb,ne,wa⟩:=sharedEdge
    have wb:= otherShared x.gap (byLast D a) (byLast D b) la lb ne wa
    apply countMapped x.gap.p x.gap.a (wa ▸ (byLast D a).wf) _ (fun _ _ _ _ n u => n (x.gap.pp u))
      (fun j _ => x.gap.ap j)
    · intro h'
      obtain ⟨sb,_⟩:=h'.resolve_left notAll
      exact False.elim (lastSeparate la.1 sb ne (wa.trans wb.symm))
    · intro j gj
      have lj : IsLate D j := ⟨gj,h j gj⟩
      by_cases eq : j=a
      · subst j
        rw [←shared x.gap (byLast D b) la ne (agreeA x.gap lb la ne.symm _) wb]
        exact (byLast D b).gap.rf
      rw [←shared x.gap (byLast D a) lj eq (agreeA x.gap la lj (Ne.symm eq) _) wa]
      exact (byLast D a).gap.rf
  have sense : ∀ a b, Good D a → Good D b → a≠b → Sensitive D (.input a) := by
    intro a b ga gb ne
    have la : IsLate D a := ⟨ga,h a ga⟩
    have lb : IsLate D b := ⟨gb,h b gb⟩
    have w:= (latePins x.gap la _ (byLast D a).wi).resolve_left
      (fun w => sharedEdge ⟨a,b,la,lb,ne,w⟩)
    exact diagLate x.gap (byLast D a) la (agreeA x.gap la lb ne _) w
  apply countMapped (fun j => (byLast D j).w) x.gap.r x.gap.rf (fun j _ => (byLast D j).wf)
  · intro a b ga gb ne eq
    exact changed D _ (sense a b ga gb ne) (byLast D b).vu
      (by rw [(byLast D b).vj ne,(byLast D b).gap.ui]) (eq ▸ (byLast D a).wi)
  · intro j gj
    by_cases eq : j=i
    · subst j; exact x.wr.symm
    intro same
    exact changed D _ (sense j i gj l.1 eq) x.gap.ub
      (by rw [x.gap.ui,x.gap.bi,h j gj]) (same.symm ▸ (byLast D j).wi)
  · intro h'
    obtain ⟨sb,j,bad⟩:=h'.resolve_left notAll
    refine ⟨_,(byLast D j).wf,?_,?_⟩
    · rw [←fixedR x.gap l sb (byLast D j).gap]
      exact (byLast D j).wr
    · intro a ga
      exact (lastSeparate (j:=j) ga sb (fun h => bad (h ▸ ga))).symm

theorem score (D : Device e M) (hn : 0<n) : Score D := by
  by_cases early : ∃ i, IsEarly D i
  · exact withEarly early.choose_spec
  have allLate : ∀ i, Good D i → e i=false := by
    intro a ga
    cases v : e a
    · rfl
    · exact False.elim (early ⟨a,ga,v⟩)
  by_cases any : ∃ i, Good D i
  · obtain ⟨i,hi⟩:=any
    exact noEarly ⟨hi,allLate i hi⟩ allLate
  have none : base D=[] := by
    cases v : base D with
    | nil => rfl
    | cons i l => exact False.elim (any ⟨i,(listed D).mp (by simp [v])⟩)
  have twoF := (byLast D ⟨0,hn⟩).twoF
  unfold Score
  rw [none,List.length_nil]
  omega

end WM.Read
#print axioms WM.Read.noEarly
#print axioms WM.Read.score
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

open scoped Classical

def bill (D : Device e M) :=
  ((List.finRange n).map (fun i => (D.pins (.input i)).length)).sum +
  (D.pins .back).length + (D.pins .post).length

noncomputable def premium (e : Word n) : Nat := if ∀ i, e i = true then 1 else 0
noncomputable def minimum (e : Word n) := 3*n+3+premium e

structure Tight (D : Device e M) : Prop where
  good : ∀ i, Good D i
  sb : Tiny D .back
  sf : (D.pins .post).length = n+1+premium e

theorem fromTight (t : Tight D) : bill D = minimum e := by
  have equal : ∀ l : List (Fin n),
      (l.map (fun i => (D.pins (.input i)).length)).sum = 2*l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,show (D.pins (.input i)).length=2 from t.good i]
      omega
  unfold bill minimum
  rw [equal,List.length_finRange,show (D.pins .back).length=2 from t.sb,t.sf]
  omega

theorem allBack (all : ∀ j, e j=true) (hn : 0<n) (sb : Tiny D .back) :
    Sensitive D .back ∧ D.pins .back ⊆ D.pins .post := by
  obtain ⟨x,hx⟩:= M.anyWait (List.finRange n) List.mem_finRange
    (fun _ => true) (fun a _ => all a)
  let g : Gap D := ⟨M.update x .back,M.move (a:=.back) hx rfl⟩
  have ed : g.u=flip (D.dir x .back) x := D.step (j:=.back) hx rfl
  have ne : D.dir x .back ≠ g.r := by
    intro h
    have latched:=g.latched
    rw [g.ub,ed,h,twice] at latched
    have bad:=congrFun (congrArg State.got (M.unique hx latched)) ⟨0,hn⟩
    contradiction
  have yes : D.gate .back x=true := (D.right hx .back).mpr rfl
  have no : D.gate .post x=false := by simpa [Enabled] using D.right hx .post
  have yb:=pin D .back ed (by rw [yes,g.ubk];decide)
  have yf:=pin D .post ed (by rw [no,g.uf];decide)
  refine ⟨linear D _ sb (g.zerosB hn sb)
     (twoEdges D _ sb ed g.ub ne yes (by rw [g.ubk];decide) g.bbk),?_⟩
  intro c hc
  rcases pair D _ sb yb g.rb ne c hc with h|h
  · rw [h];exact yf
  · rw [h];exact g.rf

theorem avoidBack (s : Sensitive D .back) (t : Last D i) : t.w ∉ D.pins .back := by
  have no : D.gate .back t.v=false := by simpa [Enabled,penult,free] using D.right t.before .back
  exact changed D _ s t.vu (by rw [no,t.gap.ubk])

theorem extraOpen (all : ∀ j, e j=true) (sb : Tiny D .back) (bad : ¬Good D i) :
    (base D).length+3 ≤ (D.pins .post).length := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨s,sub⟩:=allBack (D:=D) all hn sb
  let g:=(byLast D i).gap
  let f:=fun j => (byLast D j).w
  have mapnd : ((base D).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha _ h =>
      lastSeparate ((listed D).mp ha) sb h) (baseND D)
  have extra : (f i :: (base D).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,mapnd⟩
    intro mem
    obtain ⟨j,gj,h⟩:=List.mem_map.mp mem
    have good := (listed D).mp gj
    exact lastSeparate (j:=i) good sb (fun eq => bad (eq ▸ good)) h
  have apart : ∀ z ∈ D.pins .back, z ∉ f i :: (base D).map f := by
    intro z hz mem
    rcases List.mem_cons.mp mem with h|h
    · rw [h] at hz
      exact avoidBack s (byLast D i) hz
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    exact avoidBack s (byLast D j) hz
  have nd : (g.r :: g.a :: f i :: (base D).map f).Nodup :=
    List.nodup_cons.mpr ⟨(fun h => g.ra hn ((List.mem_cons.mp h).resolve_right (apart _ g.rb))),
      List.nodup_cons.mpr ⟨apart _ g.ab,extra⟩⟩
  have le : g.r :: g.a :: f i :: (base D).map f ⊆ D.pins .post := by
    refine List.cons_subset.mpr ⟨sub g.rb,List.cons_subset.mpr ⟨sub g.ab,List.cons_subset.mpr
      ⟨(byLast D i).wf,?_⟩⟩⟩
    intro x h
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    exact (byLast D j).wf
  simpa using nd.length_le_of_subset le

theorem budget (D : Device e M) (hn : 0<n) :
    minimum e ≤ bill D ∧ (bill D ≤ minimum e → Tight D) := by
  have add : ∀ l : List (Fin n), 3*l.length ≤
      (l.map (fun i => (D.pins (.input i)).length)).sum +
      (l.filter (fun i => decide ((D.pins (.input i)).length=2))).length := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      have two:=twoI D i
      rw [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons]
      split
      · rw [List.length_cons]; omega
      · rename_i no; simp at no;omega
  have sum:=add (List.finRange n)
  rw [List.length_finRange] at sum
  have b2:=(byLast D ⟨0,hn⟩).gap.twoB hn
  have lb := score D hn
  have f : (base D).length+1+premium e ≤ (D.pins .post).length := by
    unfold premium
    split
    · rename_i h
      exact lb.2 (.inl h)
    · exact lb.1
  unfold bill minimum
  unfold base at *
  refine ⟨by omega,?_⟩
  intro le
  have sb : Tiny D .back := by unfold Tiny;omega
  have gd : ∀ i, Good D i := by
    intro i
    apply Classical.byContradiction
    intro bad
    have xf := lb.2 (.inr ⟨sb,i,bad⟩)
    have no : ¬∀ j, e j=true := by
      intro all
      have pay:=extraOpen all sb bad
      have high : premium e = 1 := by simp [premium,all]
      unfold base at pay
      omega
    have low : premium e = 0 := by simp [premium,no]
    unfold base at xf
    omega
  have all : base D=List.finRange n := List.filter_eq_self.mpr
    (fun j _ => decide_eq_true (show (D.pins (.input j)).length=2 from gd j))
  have bs : (base D).length=n := by rw [all,List.length_finRange]
  unfold base at bs
  exact ⟨gd,sb,by omega⟩

end WM.Read
#print axioms WM.Read.budget
