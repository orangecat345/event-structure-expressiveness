import FewTaps
namespace WM.Taps
open scoped Classical
variable {J : Type}

def thin (q : Nat) (r : Rows J) :=
  ∀ x, x∈r → ∃ l : List J, l.length≤q ∧ ∀ j, x j=false → j∈l
def invert (x : J → Bool) := fun j => !x j

private theorem clean (s : List J) : ∃ t : List J, t.Nodup ∧ ∀ i, i∈t ↔ i∈s := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons i s ih =>
    obtain ⟨t,d,p⟩:=ih
    by_cases h : i∈t
    · refine ⟨t,d,?_⟩
      intro j
      rw [p,List.mem_cons]
      exact ⟨Or.inr,fun q=>q.elim (fun e=>e.symm ▸ (p i).mp h) id⟩
    · exact ⟨i::t,List.nodup_cons.mpr ⟨h,d⟩,by simp [p]⟩

theorem smallComplement {k : Nat} {r t : Rows J}
    (eq : equal k r t) (u : thin k r) (v : thin k t) : r.Perm t := by
  apply sparse r.length _ _ _ Nat.lt_two_pow_self
  intro s _
  obtain ⟨q,d,p⟩:=clean s
  have same : absent s=absent q := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [absent,p]
  rw [same]
  by_cases h : q.length≤k
  · exact eq q h
  have dead (f : Rows J) (w : thin k f) : f.countP (absent q)=0 := by
    rw [List.countP_eq_zero]
    intro x hx ax
    obtain ⟨l,b,g⟩:=w x hx
    have sub : q ⊆ l := by
      intro i hi
      exact g i (by simpa using List.all_eq_true.mp ax i hi)
    exact h (Nat.le_trans (d.length_le_of_subset sub) b)
  rw [dead r u,dead t v]

theorem opposite {k : Nat} {r t : Rows J} (eq : equal k r t) :
    equal k (r.map invert) (t.map invert) := by
  intro s h
  induction s generalizing r t k with
  | nil =>
    have e (u:Rows J) : u.countP (absent [])=u.length :=
      List.countP_eq_length.mpr (fun _ _=>rfl)
    rw [e,e,List.length_map,List.length_map,sameSize eq]
  | cons i s ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have q:=ih (separate eq i).1 (by simpa using h)
      have g (l : Rows J) :
          ((l.filter (fun x=>x i)).map invert).countP (absent s) =
          (l.map invert).countP (absent (i::s)) := by
        rw [List.countP_map,List.countP_map]
        simp only [List.countP_eq_length_filter,List.filter_filter]
        have e : (fun x:J → Bool => (absent s ∘ invert) x && x i) =
            (absent (i::s) ∘ invert) := by
          funext x
          simp [invert,absent,Bool.and_comm]
        rw [e]
      rw [←g,←g]
      exact q

theorem smallRank {k : Nat} {r t : Rows J}
    (eq : equal k r t) (u : thin k (r.map invert)) (v : thin k (t.map invert)) : r.Perm t := by
  have p:=(smallComplement (opposite eq) u v).map invert
  have inv : invert ∘ (invert (J:=J))=id := by
    funext x i
    simp [invert]
  simpa [List.map_map,inv] using p

theorem recover {k : Nat} {r t : Rows J} (eq : equal k r t)
    (bound : r.length<2^k ∨ (thin k r ∧ thin k t) ∨
       (thin k (r.map invert) ∧ thin k (t.map invert))) : r.Perm t := by
  rcases bound with h|⟨u,v⟩|⟨u,v⟩
  · exact sparse _ _ _ eq h
  · exact smallComplement eq u v
  · exact smallRank eq u v

end WM.Taps
#print axioms WM.Taps.smallComplement
#print axioms WM.Taps.opposite
#print axioms WM.Taps.smallRank
#print axioms WM.Taps.recover

