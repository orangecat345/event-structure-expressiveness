import ReadTwo
namespace Spectrum.History.Commands
open scoped Classical
namespace Inquiry
set_option maxHeartbeats 750000

variable {I : Type} {p q s : I → I → Prop} {X Y Z B : I → Prop} {x y z : I}

variable {G H F K : (I → Prop) → Prop}

/-- A missing equivalence class with no strictly smaller missing class. -/
def border (p : I → I → Prop) (X : I → Prop) (i : I) :=
  ¬X i ∧ ∀ j, p i j → ¬X j → p j i
def alone (p : I → I → Prop) (i : I) :=
  ∀ j, p i j → p j i → i=j

noncomputable def short (L : List I) (p : I → I → Prop) (i : I) :=
  L.countP (fun j=>decide (p i j))

theorem strictRows (L : List I) (h : Ordered p)
    (a : p x y) (b : ¬p y x) (m : x∈L) : short L p y < short L p x := by
  unfold short
  induction L with
  | nil => simp at m
  | cons t L ih =>
    have z : ∀ j,p y j → p x j := fun _ v=>h.trans a v
    have r:=List.countP_mono_left (l:=L) (p:=fun j=>decide (p y j))
      (q:=fun j=>decide (p x j)) (fun j _ k=>decide_eq_true (z j (of_decide_eq_true k)))
    rw [List.countP_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp m with e|e
    · subst t
      rw [ite_eq_left (h.ref x),ite_eq_right b]
      omega
    · have w:=ih e
      split <;> split <;> grind

theorem findEnd (L : List I) (full : ∀ i,i∈L) (h : Ordered p)
    (n : ¬X x) : ∃ j,p x j ∧ border p X j := by
  generalize eq : short L p x = k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases e : ∀ j,p x j → ¬X j → p j x
    · exact ⟨x,h.ref x,n,e⟩
    obtain ⟨y,u⟩:=Classical.not_forall.mp e
    have r : p x y := Classical.byContradiction fun z=>u (fun t=>False.elim (z t))
    have s : ¬X y := fun z=>u (fun _ k=>False.elim (k z))
    have v : ¬p y x := fun z=>u (fun _ _=>z)
    have t:=strictRows L h r v (full x)
    obtain ⟨j,f,d⟩:=ih (short L p y) (by omega) s rfl
    exact ⟨j,h.trans r f,d⟩

theorem reconstruct (L : List I) (full : ∀ i,i∈L) (h : Ordered p) (i : ideal p X) :
    X x ↔ ∀ j,border p X j → ¬p x j := by
  exact ⟨fun a _ b k=>b.1 (i a k),fun e=>Classical.byContradiction fun n=>by
    obtain ⟨j,t,r⟩:=findEnd L full h n
    exact e _ r t⟩

theorem allOrNone (h : Ordered p) (a : border p X x)
    (r : p x y) (s : p y x) (i : ideal p X) : border p X y := by
  exact ⟨fun t=>a.1 (i t s),fun z w v=>h.trans (a.2 _ (h.trans r w) v) r⟩

theorem singleExtension (a : border p X x) (i : ideal p X)
    (w : alone p x) : ideal p (insert X x) := by
  intro y z b t
  rcases b with b|b
  · exact .inl (i b t)
  subst y
  by_cases k : X z
  · exact .inl k
  exact .inr (w z t (a.2 z t k)).symm

theorem atMostOne (t : low (ideal p) X)
    (a : border p X x) (b : border p X y) (r : alone p x) (s : alone p y) :
    x=y := t.2 a.1 b.1 (singleExtension a t.1 r) (singleExtension b t.1 s)

theorem smallCode (L : List I) (full : ∀ i,i∈L) (h : Ordered p)
    (a : low (ideal p) X) (b : low (ideal p) Y)
    (multi : ∀ i, ¬alone p i → (border p X i ↔ border p Y i))
    (single : ∀ i, alone p i → (border p X i ↔ border p Y i)) : X=Y := by
  have d : border p X = border p Y := by
    funext i;apply propext
    exact (Classical.em (alone p i)).elim (single i) (multi i)
  funext i;apply propext
  rw [reconstruct L full h a.1,reconstruct L full h b.1,d]

end Inquiry
end Spectrum.History.Commands
#print axioms Spectrum.History.Commands.Inquiry.strictRows
#print axioms Spectrum.History.Commands.Inquiry.findEnd
#print axioms Spectrum.History.Commands.Inquiry.reconstruct
#print axioms Spectrum.History.Commands.Inquiry.allOrNone
#print axioms Spectrum.History.Commands.Inquiry.singleExtension
#print axioms Spectrum.History.Commands.Inquiry.atMostOne
#print axioms Spectrum.History.Commands.Inquiry.smallCode
