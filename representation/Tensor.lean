import Std

/- Integer-scaled dual LP certificates for fractional coloring.
   ok means no immediate guard conflict. Equal fibres cannot share
   a color across distinct residual vertices. -/
namespace GuardTensor

structure Interface (A F : Type) where
  fibre : A → F
  ok : A → A → Prop

variable {A B F G : Type}

def tensor (X : Interface A F) (Y : Interface B G) : Interface (A × B) (F × G) :=
  ⟨fun p => (X.fibre p.1,Y.fibre p.2),
   fun p q => X.ok p.1 q.1 ∧ Y.ok p.2 q.2⟩

def Free (X : Interface A F) (l : List A) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, X.ok a b) ∧ l.Pairwise (fun x y => X.fibre x ≠ X.fibre y)

def Pack (X : Interface A F) (w : A → Nat) (D : Nat) : Prop :=
  ∀ l, Free X l → (l.map w).sum ≤ D

private theorem split (l : List A) (p : A → Bool) (w : A → Nat) :
    (l.map w).sum = ((l.filter p).map w).sum +
                     ((l.filter (fun x => !p x)).map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp,ih] <;> omega

private theorem scale (l : List (A × B)) (w : A → Nat) (v : B → Nat) (m : Nat)
    (h : ∀ x ∈ l, w x.1 ≤ m) :
    (l.map (fun x => w x.1 * v x.2)).sum ≤ m * ((l.map Prod.snd).map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h a (by simp)))
      (ih (fun x hx => h x (by simp [hx])))

private theorem reps (X : Interface A F) (Y : Interface B G)
    (w : A → Nat) (v : B → Nat) (D : Nat) (hy : Pack Y v D)
    (l : List (A × B)) (h : Free (tensor X Y) l) :
    ∃ r : List A, (∀ a ∈ r, ∃ b, (a,b) ∈ l) ∧
      r.Pairwise (fun x y => X.fibre x ≠ X.fibre y) ∧
      (l.map (fun x => w x.1 * v x.2)).sum ≤ (r.map w).sum * D := by
  classical
  cases eq : (l.map (fun z => w z.1)).max? with
  | none =>
    have hl := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp eq)
    exact ⟨[],by simp [hl]⟩
  | some m =>
    obtain ⟨hm,top⟩ := List.max?_eq_some_iff.mp eq
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    let p := fun z : A × B => decide (X.fibre z.1 = X.fibre x.1)
    let q := fun z => !p z
    have small : (l.filter q).length < l.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp [q,p]⟩
    have reduced : Free (tensor X Y) (l.filter q) :=
      ⟨fun a ha b hb => h.1 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
        h.2.filter q⟩
    obtain ⟨r,sub,uniq,bd⟩ := reps X Y w v D hy (l.filter q) reduced
    have slice : Free Y ((l.filter p).map Prod.snd) := by
      constructor
      · intro a ha b hb
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
        exact (h.1 u (List.mem_filter.mp hu).1 t (List.mem_filter.mp ht).1).2
      · apply List.pairwise_map.mpr
        apply (h.2.filter p).imp_of_mem
        intro a b ha hb ne e
        have ea := of_decide_eq_true (List.mem_filter.mp ha).2
        have eb := of_decide_eq_true (List.mem_filter.mp hb).2
        exact ne (Prod.ext (ea.trans eb.symm) e)
    refine ⟨x.1 :: r,?_,List.pairwise_cons.mpr ⟨?_,uniq⟩,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with ha|ha
      · subst a
        exact ⟨x.2,hx⟩
      · obtain ⟨b,hb⟩ := sub a ha
        exact ⟨b,(List.mem_filter.mp hb).1⟩
    · intro a ha e
      obtain ⟨b,hb⟩ := sub a ha
      have z := (List.mem_filter.mp hb).2
      simp [q,p,e] at z
    · rw [split l p, List.map_cons,List.sum_cons,Nat.add_mul]
      apply Nat.add_le_add _ bd
      apply Nat.le_trans (scale (l.filter p) w v (w x.1) ?_)
      · exact Nat.mul_le_mul_left _ (hy _ slice)
      · intro z hz
        rw [he]
        exact top _ (List.mem_map.mpr ⟨z,(List.mem_filter.mp hz).1,rfl⟩)
termination_by l.length
decreasing_by exact small

theorem pack_tensor (X : Interface A F) (Y : Interface B G)
    (w : A → Nat) (v : B → Nat) (M D : Nat)
    (hx : Pack X w M) (hy : Pack Y v D) :
    Pack (tensor X Y) (fun x => w x.1 * v x.2) (M * D) := by
  intro l h
  obtain ⟨r,sub,uniq,bd⟩ := reps X Y w v D hy l h
  apply Nat.le_trans bd
  apply Nat.mul_le_mul_right
  apply hx
  refine ⟨?_,uniq⟩
  intro a ha b hb
  obtain ⟨c,hc⟩ := sub a ha
  obtain ⟨d,hd⟩ := sub b hb
  exact (h.1 _ hc _ hd).1

#print axioms pack_tensor
end GuardTensor
