import OrbitBill
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Cube
variable {I : Type} [DecidableEq I] {N : Net I} {m : Nat} {x y z : Counts I} {i j : I}

def ix (L : List I) (all : ∀ i, i∈L) (a : I) : Fin L.length :=
  ⟨L.idxOf a,List.idxOf_lt_length_iff.mpr (all a)⟩

theorem ixEq (L : List I) (all : ∀ i, i∈L) (a : I) : L.get (ix L all a)=a :=
  List.getElem_idxOf _

theorem ixInj (L : List I) (all : ∀ i, i∈L) : Function.Injective (ix L all) := by
  intro i j e
  simpa only [ixEq] using congrArg L.get e

noncomputable def marks (p : I → Fin m) (x : Counts I) : Word m :=
  fun k => decide (∃ i, p i=k ∧ x i%2=1)

omit [DecidableEq I] in
theorem valueAt {p : I → Fin m} (inj : Function.Injective p) (x : Counts I) (i : I) :
    marks p x (p i)=decide (x i%2=1) := by
  have h : (∃ a, p a=p i ∧ x a%2=1) ↔ x i%2=1 :=
    ⟨by rintro ⟨a,b,e⟩;exact inj b ▸ e,fun g => ⟨i,rfl,g⟩⟩
  simp [marks,h]

theorem markStep {p : I → Fin m} (inj : Function.Injective p) (x : Counts I) (i : I) :
    marks p (step x i) = Cube.flip (p i) (marks p x) := by
  funext k
  by_cases e : k=p i
  · subst k
    rw [atI,valueAt inj,valueAt inj]
    by_cases a : x i%2=1
    · have b : (x i+1)%2≠1 := by omega
      simp [step,a,b]
    have b : (x i+1)%2=1 := by omega
    simp [step,a,b]
  rw [away e]
  have h : (∃ a, p a=k ∧ step x i a%2=1) ↔ ∃ a, p a=k ∧ x a%2=1 := by
    constructor <;> rintro ⟨a,g,b⟩ <;>
      have n : a≠i := by rintro rfl;exact e g.symm
    · exact ⟨a,g,by simpa [step,n] using b⟩
    exact ⟨a,g,by simpa [step,n] using b⟩
  simp [marks,h]

noncomputable def layout (N : Net I) (R : I → List I)
    (g : ∀ j, Incident N j (R j)) (s : ∀ j, N.one j)
    (p : I → Fin m) (inj : Function.Injective p) : Board N m where
  code := marks p
  pins j := p j :: (R j).map p
  nd := by
    intro j
    apply List.nodup_cons.mpr
    refine ⟨?_,distinctOn (g j).1 (fun _ _ _ _ => @inj _ _)⟩
    intro e
    obtain ⟨i,u,h⟩:=List.mem_map.mp e
    exact (((g j).2 _).mp u).1 (inj h)
  dir _ := p
  gate := by
    intro x y u v j e
    have same (a : I) (m : p a ∈ p j :: (R j).map p) : x a%2=y a%2 := by
      have h:=e _ m
      rw [valueAt inj,valueAt inj] at h
      simp at h
      omega
    have b:=same j (by simp)
    rw [N.realization (s j) _ u.1,N.realization (s j) _ v.1]
    have k (i : I) (c : N.cover i j) : (x j-x i)%2=(y j-y i)%2 := by
      have a:=same i (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i,((g j).2 i).mpr c,rfl⟩)))
      omega
    exact ⟨fun t i c => (k i c) ▸ t i c,fun t i c => (k i c).symm ▸ t i c⟩
  move _ _ := markStep inj _ _
  same := by intro x y i _ _ _ b;rw [markStep inj,markStep inj,b]

theorem attain (R : I → List I) (g : ∀ j, Incident N j (R j)) (s : ∀ j, N.one j)
    (L : List I) (all : ∀ i, i ∈ L) :
    ∃ B : Board N L.length, tariff B L=base R L := by
  refine ⟨layout N R g s (ix L all) (ixInj L all),?_⟩
  simp [tariff,base,layout]

theorem sharpAny (big : spare I)
    (R : I → List I) (g : ∀ j, Incident N j (R j))
    (L : List I) (all : ∀ i, i ∈ L) :
    (∃ m, ∃ B : Board N m, tariff B L≤base R L) ↔ (∀ j, N.one j) := by
  constructor
  · rintro ⟨m,B,k⟩ j
    exact ((everySharp B big R g L all).2 k j).1
  intro s
  obtain ⟨B,e⟩:=attain R g s L all
  exact ⟨_,B,Nat.le_of_eq e⟩
end WM.Orbit
#print axioms WM.Orbit.ixInj
#print axioms WM.Orbit.markStep
#print axioms WM.Orbit.layout
#print axioms WM.Orbit.attain
#print axioms WM.Orbit.sharpAny

