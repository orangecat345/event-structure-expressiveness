import Cube
namespace WM.Cube
open Chart
variable {n : Nat}

def Hit (c : Chart n (n+1)) (x : Word (n+1)) := ∃ s, c.key s=x
def Apart (a b : Chart n (n+1)) := ∀ s t, a.key s ≠ b.key t

theorem miss (c : Chart n (n+1)) :
    ∃ j, (∀ i, c.dir (origin n) i ≠ j) ∧
          ∀ k, k ≠ j → ∃ i, c.dir (origin n) i = k := by
  let d := c.dir (origin n)
  let l := (List.finRange n).map d
  have nd : l.Nodup := mapND (c.dirInj _) (List.nodup_finRange _)
  have len : l.length=n := by simp [l]
  have ex : ∃ j : Fin (n+1), j ∉ l := by
    apply Classical.byContradiction
    intro h
    have sub : List.finRange (n+1) ⊆ l :=
      fun j _ => Classical.byContradiction (fun p => h ⟨j,p⟩)
    have le := (List.nodup_finRange _).length_le_of_subset sub
    rw [List.length_finRange,len] at le
    omega
  obtain ⟨j,hj⟩ := ex
  refine ⟨j,fun i e => hj (List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩),?_⟩
  intro k ne
  have here : k ∈ l := by
    apply Classical.byContradiction
    intro no
    have nd2 : (k::j::l).Nodup := List.nodup_cons.mpr
      ⟨by simp [ne,no],List.nodup_cons.mpr ⟨hj,nd⟩⟩
    have le := nd2.length_le_of_subset (l₂:=List.finRange (n+1)) (fun x _ => List.mem_finRange x)
    simp only [List.length_finRange,List.length_cons,len] at le
    omega
  obtain ⟨i,_,eq⟩ := List.mem_map.mp here
  exact ⟨i,eq⟩

/-- The whole image of an injective one-flip n-cube in n+1 bits is a facet. -/
theorem facet (c : Chart n (n+1)) :
    ∃ j, ∀ y, Hit c y ↔ y j = c.key (origin n) j := by
  obtain ⟨j,hj,onto⟩ := miss c
  refine ⟨j,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩;exact c.common hj x
  · intro h
    let x := fun i => c.key (origin n) (c.dir (origin n) i) ^^ y (c.dir (origin n) i)
    refine ⟨x,?_⟩
    funext k
    by_cases eq : k=j
    · rw [eq,c.common hj,h]
    · obtain ⟨i,rfl⟩ := onto k eq
      rw [c.signal]; simp [x]

theorem cross {a b : Chart n (n+1)} {w : Word (n+1)}
    (ha : ¬Hit a w) (hb : ¬Hit b w) :
    ∃ s t, a.key s=b.key t := by
  apply Classical.byContradiction
  intro no
  have nd : (w::((words n).map a.key ++ (words n).map b.key)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr
      ⟨mapND a.inj (wordsND n),mapND b.inj (wordsND n),?_⟩⟩
    · intro hw
      rcases List.mem_append.mp hw with e|e
      · obtain ⟨x,_,eq⟩ := List.mem_map.mp e
        exact ha ⟨x,eq⟩
      · obtain ⟨x,_,eq⟩ := List.mem_map.mp e
        exact hb ⟨x,eq⟩
    · intro p hp q hq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
      exact fun e => no ⟨x,y,e⟩
  have le := nd.length_le_of_subset (l₂:=words (n+1)) (fun x _ => wordsAll x)
  simp only [List.length_cons,List.length_append,List.length_map,wordsLen,Nat.pow_succ] at le
  omega

theorem outside {c : Chart n (n+1)} {w u : Word (n+1)} {i : Fin (n+1)}
    (inside : Hit c u) (out : ¬Hit c w) (edge : Adj u w)
    (face : ∀ y, Hit c y ↔ y i=c.key (origin n) i) : w=flip i u := by
  obtain ⟨j,rfl⟩ := edge
  by_cases ji : j=i
  · rw [ji]
  · exact False.elim (out ((face _).mpr (by rw [away (Ne.symm ji)]; exact (face _).mp inside)))

theorem oneNeighbor {c : Chart n (n+1)} {w x y : Word (n+1)}
    (a : Hit c x) (b : Hit c y) (out : ¬Hit c w) (s : Adj x w) (t : Adj y w) :
    x=y := by
  obtain ⟨i,h⟩ := facet c
  have eq:=(outside a out s h).symm.trans (outside b out t h)
  simpa using congrArg (flip i) eq

def top (n : Nat) : Word n := fun _ => true

/-- Adjacent collection intervals sharing a code share their completed code
    if completion of the remaining actions is deterministic. -/
def Consistent (a b : Chart n (n+1)) :=
  ∀ s t, a.key s=b.key t → a.key (top n)=b.key (top n)

/-- Two consecutive order-free collecting intervals cannot use n+1 bits
    with one-bit updates. The post state is outside both intervals. -/
theorem noSerial (hn : 0<n) (a b : Chart n (n+1)) (w : Word (n+1))
    (agree : Consistent a b) (ha : ¬Hit a w) (hb : ¬Hit b w)
    (p : Adj (a.key (top n)) w) (r : Adj w (b.key (origin n))) : False := by
  obtain ⟨s,t,eq⟩ := cross ha hb
  rw [agree s t eq] at p
  have equal:=b.inj (oneNeighbor ⟨_,rfl⟩ ⟨_,rfl⟩ hb p (reverse r))
  have bad:=congrFun equal ⟨0,hn⟩
  contradiction

/-- With the old return an independent event in the next interval, only
    one action connects consecutive cubes. Their images are disjoint. -/
theorem directApart (h : 2≤n) (a b : Chart n (n+1)) (agree : Consistent a b)
    (p : Adj (a.key (top n)) (b.key (origin n))) : Apart a b := by
  intro s t eq
  rw [agree s t eq] at p
  obtain ⟨j,u⟩:=p
  obtain ⟨k,hk,onto⟩:=miss b
  have ne : j≠k := by
    intro same; subst j
    have ev:= congrFun u k
    rw [atI,b.common hk (top n)] at ev
    simp at ev
  obtain ⟨i,rfl⟩:=onto j ne
  rw [←b.rigid (top n) (origin n) i,←b.turn] at u
  have bad:=b.inj u
  let l : Fin n := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have other : l≠i := by
    intro he
    have ev := congrArg Fin.val he
    by_cases hi : i.val=0
    · simp [l,hi] at ev
    · simp [l,hi] at ev; omega
  have ev:=congrFun bad l
  simp [away other,origin,top] at ev
end WM.Cube
#print axioms WM.Cube.facet
#print axioms WM.Cube.noSerial
#print axioms WM.Cube.directApart

