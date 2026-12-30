import RankTaps
namespace WM.Taps
open scoped Classical
variable {J : Type}

def add (b : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => b
  | i+1 => x i

def change (i : Nat) (x : Nat → Bool) := fun j => if j=i then !x j else x j

def family : Nat → Bool → Rows Nat
  | 0,b => [add b (fun _=>false)]
  | k+1,b => (family k b).map (add false) ++ (family k (!b)).map (add true)

theorem size (k : Nat) (b : Bool) : (family k b).length=2^k := by
  induction k generalizing b with
  | zero => simp [family]
  | succ k ih => simp [family,ih,Nat.pow_succ];omega

theorem zeroMem (k : Nat) : (fun _=>false) ∈ family k false := by
  induction k with
  | zero =>
    simp [family]
    funext i;cases i <;> rfl
  | succ k ih =>
    rw [family,List.mem_append]
    exact .inl (List.mem_map.mpr ⟨_,ih,by funext i;cases i <;> rfl⟩)

theorem oddMem {k : Nat} {x : Nat → Bool} (h : x ∈ family k true) :
    ∃ i, i≤k ∧ x i=true := by
  induction k generalizing x with
  | zero =>
    simp [family] at h
    exact ⟨0,by omega,by rw [h];rfl⟩
  | succ k ih =>
    rw [family,List.mem_append,List.mem_map,List.mem_map] at h
    rcases h with ⟨a,h,rfl⟩ | ⟨a,_,rfl⟩
    · obtain ⟨i,q,t⟩:=ih h
      exact ⟨i+1,by omega,t⟩
    · exact ⟨0,by omega,rfl⟩

theorem togglePerm (k i : Nat) (h : i≤k) (b : Bool) :
    ((family k b).map (change i)).Perm (family k (!b)) := by
  have start (v : Bool) : change 0 ∘ add v = add (!v) := by
    funext x j
    cases j <;> simp [change,add]
  have next (i : Nat) (v : Bool) : change (i+1) ∘ add v = add v ∘ change i := by
    funext x j
    cases j <;> simp [change,add]
  induction k generalizing i b with
  | zero =>
    have : i=0 := by omega
    have u:=congrFun (start b) (fun _=>false)
    change change 0 (add b (fun _=>false))=add (!b) (fun _=>false) at u
    simp [family,this,u]
  | succ k ih =>
    cases i with
    | zero =>
      simp only [family,List.map_append,List.map_map,start,Bool.not_not]
      exact List.perm_append_comm
    | succ i =>
      have u:=ih i (by omega) b
      have v:=ih i (by omega) (!b)
      simp only [family,List.map_append,List.map_map,next]
      simpa only [List.map_map] using
        (u.map (add false)).append (v.map (add true))

theorem unseen {k : Nat} (s : List J) (cap : s.length≤k) (idx : J → Nat) :
    ∃ i, i≤k ∧ i ∉ s.map idx := by
  apply Classical.byContradiction
  intro h
  have sub : List.range (k+1) ⊆ s.map idx := by
    intro i hi
    exact Classical.byContradiction (fun e=>h ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),e⟩)
  have :=List.nodup_range.length_le_of_subset sub
  simp at this
  omega

theorem localProbe (k : Nat) (code : (Nat → Bool) → J → Bool) (idx : J → Nat)
    (small : ∀ i, i≤k → ∀ j, idx j≠i → ∀ v, code (change i v) j=code v j) :
    equal k ((family k false).map code) ((family k true).map code) := by
  intro s le
  obtain ⟨i,w,h⟩:=unseen s le idx
  have g:=(togglePerm k i w false).map code
  simp only [Bool.not_false] at g
  rw [←g.countP_eq,List.map_map,List.countP_map,List.countP_map]
  apply List.countP_congr
  intro v _
  change absent s (code v)=true ↔ absent s (code (change i v))=true
  simp only [absent,List.all_eq_true]
  have eq (j : J) (a : j∈s) :=
    small i w j (fun e=>h (List.mem_map.mpr ⟨j,a,e⟩)) v
  exact ⟨fun f j a=>by rw [eq j a];exact f j a,fun f j a=>by rw [←eq j a];exact f j a⟩

end WM.Taps
#print axioms WM.Taps.size
#print axioms WM.Taps.zeroMem
#print axioms WM.Taps.oddMem
#print axioms WM.Taps.togglePerm
#print axioms WM.Taps.localProbe

