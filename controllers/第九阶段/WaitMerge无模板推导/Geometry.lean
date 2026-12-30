import Faces

namespace WM.Cube
open Chart
variable {n : Nat}

theorem fixedComplement (a : Chart n (n+1)) {j : Fin (n+1)}
    (fixed : ∀ x, a.key x j=a.key (origin n) j) :
    a.key (top n) = flip j (fun k => !a.key (origin n) k) := by
  obtain ⟨p,_,onto⟩ := miss a
  have same : j=p := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,eq⟩ := onto j ne
    have h:=a.signal (top n) i
    rw [eq,fixed (top n)] at h
    simp [top] at h
  subst p
  funext k
  by_cases kj : k=j
  · simp [kj,fixed]
  · obtain ⟨i,rfl⟩:=onto k kj
    rw [a.signal,away kj]; simp [top]

def trigger (rst : Word (n+1)) (j : Fin (n+1)) (x : Word (n+1)) :=
  ∀ k, k≠j → (x k ^^ rst k) ≠ (x j ^^ rst j)

theorem patterns (r : Word (n+1)) (j : Fin (n+1)) (x : Word (n+1)) :
    trigger r j x ↔ x=flip j (fun k => !r k) ∨ x=flip j r := by
  constructor
  · intro h
    by_cases q : x j=r j
    · left;funext k
      by_cases kj : k=j
      · simp [kj,q]
      · rw [away kj]
        have ne := h k kj
        rw [q] at ne
        cases a : x k <;> cases b : r k <;> simp_all
    · right;funext k
      by_cases kj : k=j
      · subst k
        cases a : x j <;> cases b : r j <;> simp_all
      · rw [away kj]
        have ne := h k kj
        cases a : x k <;> cases b : r k <;> cases c : x j <;> cases d : r j <;> simp_all
  · rintro (rfl|rfl) k ne <;> simp [away ne]

/-- Phase-free derivation. A full independent return interval has d independent
    actions. At d+1 bits, swap convergence and one physical change per edge
    force complementary facets and exactly the two consensus excitations.
    No assignment of actions to coordinates was supplied. -/
theorem geometricConsensus (h : 2≤n) (a b : Chart n (n+1))
    (agree : Consistent a b) (p : Adj (a.key (top n)) (b.key (origin n))) :
    ∃ j, (∀ x, Hit a x ↔ x j = a.key (origin n) j) ∧
          (∀ x, Hit b x ↔ x j ≠ a.key (origin n) j) ∧
          b.key (origin n) = flip j (a.key (top n)) ∧
          (∀ x, trigger (a.key (origin n)) j x ↔ x=a.key (top n) ∨ x=b.key (top n)) := by
  have dis := directApart h a b agree p
  obtain ⟨j,f⟩ := facet a
  have off : ∀ t, ¬Hit a (b.key t) := by
    rintro t ⟨s,eq⟩; exact dis s t eq
  have fixedA : ∀ s, a.key s j=a.key (origin n) j := fun s => (f _).mp ⟨s,rfl⟩
  have diff : ∀ t, b.key t j ≠ a.key (origin n) j := fun t eq => off _ ((f _).mpr eq)
  have fixedB : ∀ t, b.key t j=b.key (origin n) j := by
    intro t
    have d := diff t
    have e := diff (origin n)
    cases v : a.key (origin n) j <;> simp [v] at d e <;> simp [d,e]
  obtain ⟨k,g⟩ := facet b
  have kj : k=j := by
    apply Classical.byContradiction
    intro ne
    have inB : Hit b (flip j (b.key (origin n))) := (g _).mpr (away ne _)
    obtain ⟨x,hx⟩:=inB
    have s:=fixedB x
    rw [hx] at s
    simp at s
  subst k
  have step := outside (c:=a) ⟨_,rfl⟩ (off _) p f
  have antipodal : b.key (origin n)=(fun i => !a.key (origin n) i) := by
    rw [step,fixedComplement a fixedA,twice]
  refine ⟨j,f,?_,step,?_⟩
  · intro x
    rw [g,antipodal]
    cases u : x j <;> cases v : a.key (origin n) j <;> simp [v]
  · intro x
    rw [patterns,fixedComplement a fixedA,fixedComplement b fixedB,antipodal]
    simp
end WM.Cube
#print axioms WM.Cube.geometricConsensus

