import OddTaps
namespace WM.Taps
open scoped Classical
variable {J : Type}

variable {n q l : Nat}

def choose (q l : Nat) (v : Nat → Bool) (j : Fin n) :=
  if j.val < q then v j.val else
  if j.val < q+l then
    if j.val-q<q then !(v (j.val-q)) else true
  else false

def address (q : Nat) (j : Fin n) := if j.val<q then j.val else j.val-q

theorem listens (n k l : Nat) :
    equal k ((family k false).map (choose (n:=n) (k+1) l))
      ((family k true).map (choose (n:=n) (k+1) l)) := by
  apply localProbe _ _ (address (k+1))
  intro i _ j ne v
  unfold address at ne
  unfold choose change
  split at ne <;> split <;> try omega
  all_goals grind

def label (hn : 0<n) (a : Nat) : Fin n := ⟨min (n-1) a,by omega⟩

theorem carry {w : Fin n → Bool} (hn : 0<n) (p : Nat) (g : Nat → Nat)
    (fit : ∀ j : Fin n, w j=false → ∃ i, i<p ∧ g i=j.val) :
    ∃ t : List (Fin n), t.length≤p ∧ ∀ j, w j=false → j∈t := by
  refine ⟨(List.range p).map (label hn ∘ g),by simp,?_⟩
  intro j h
  obtain ⟨i,u,t⟩:=fit j h
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr u,?_⟩
  apply Fin.ext
  simp [label,t]
  omega

theorem lower (h : q+l≤n) (qp : 0<q) (r : Rows Nat) :
    thin (n-l) (r.map (choose (n:=n) q l)) := by
  intro w x
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp x
  let g:=fun i=>if i<q then
    (if i<l ∧ v i=true then i+q else i) else i+l
  apply carry (by omega) _ g
  intro j off
  unfold choose at off
  split at off
  · exact ⟨j.val,by omega,by simp [g,off,show j.val<q by omega]⟩
  · split at off
    · split at off
      · have a : v (j.val-q)=true := by simpa using off
        exact ⟨j.val-q,by omega,by simp [g,a,show j.val-q<l by omega,show j.val-q<q by omega]; omega⟩
      · contradiction
    · exact ⟨j.val-l,by omega,by unfold g;split <;> omega⟩

theorem upper (h : q+l≤n) (qp : 0<q) (r : Rows Nat) :
    thin (max q l) ((r.map (choose (n:=n) q l)).map invert) := by
  intro w x
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp x
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp hu
  let g:=fun i=>if i<q ∧ v i=true then i else q+i
  apply carry (by omega) _ g
  intro j premise
  have yes : choose (n:=n) q l v j=true := by simpa [invert] using premise
  unfold choose at yes
  split at yes
  · exact ⟨j.val,by omega,by simp [g,yes,show j.val<q by omega]⟩
  · split at yes
    · refine ⟨j.val-q,by omega,?_⟩
      unfold g
      split at yes <;> split <;> grind
    · contradiction

theorem different (h : q+l≤n) {k : Nat} (qk : q=k+1) :
    ¬ ((family k false).map (choose (n:=n) q l)).Perm
      ((family k true).map (choose (n:=n) q l)) := by
  intro perm
  have inFirst : choose (n:=n) q l (fun _=>false) ∈
      (family k false).map (choose (n:=n) q l) :=
    List.mem_map.mpr ⟨_,zeroMem k,rfl⟩
  obtain ⟨v,hv,e⟩:=List.mem_map.mp (perm.mem_iff.mp inFirst)
  obtain ⟨i,t,g⟩:=oddMem hv
  have a:=congrFun e ⟨i,by omega⟩
  simp [choose,show i<q by omega,g] at a

end WM.Taps
#print axioms WM.Taps.listens
#print axioms WM.Taps.lower
#print axioms WM.Taps.upper
#print axioms WM.Taps.different

