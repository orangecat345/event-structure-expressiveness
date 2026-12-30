import FanBox
namespace WM.Returns
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J B : Type} [DecidableEq J] [DecidableEq B] (D : B → J → Bool)

variable (l : List (Ev J B)) (al : ∀ a, a ∈ l)

theorem postAll (a : Ev J B) :
    (graph D l al).cover a .post ↔
       (∃ i, a=.input i) ∨ ∃ b, a=.back b ∧ ∀ i, D b i=false := by
  cases a with
  | post => simp [cover]
  | input i =>
    refine ⟨fun _ => .inl ⟨i,rfl⟩,fun _=>⟨by simp,?_⟩⟩
    intro k g u
    cases k <;> simp_all [graph,dist] <;> grind
  | back b =>
    simp
    constructor
    · intro c i
      have z:=c.2 (.input i) (by simp) (by simp)
      simp [graph,dist] at z
      grind
    · intro t
      refine ⟨by simp,?_⟩
      intro k g u
      cases k <;> simp_all [graph,dist] <;> grind

theorem syncAll (b₀ : B) {x : Counts (Ev J B)} (p : (graph D l al).Walk (fun _=>0) x)
    (a : Ev J B) :
    (graph D l al).ready x a ↔
      ∀ (b : B) (v : Act J), port b v=a →
        WM.Enabled (fun i=> !(D b i)) (Slice.unpack (x ∘ port b)) v := by
  have ok:=(graph D l al).walk_valid p (fun i j=>by simpa using (graph D l al).pos i j)
  have proj (b : B) := Slice.projected_perm _ _ _ (localTable D l al b) (inject b) ok
  constructor
  · intro r b v eq
    apply (proj b v).mp
    rw [eq]
    exact fun _ _=>r _
  intro t
  cases a with
  | post =>
    rw [(graph D l al).reduced ok]
    intro a c
    have nr:=c.1
    rcases (postAll D l al a).mp c with ⟨i,rfl⟩|⟨b,rfl,_⟩
    · exact (proj b₀ .post).mpr (t b₀ .post rfl) _ ⟨.input i,rfl⟩ nr
    · exact (proj b .post).mpr (t b .post rfl) _ ⟨.back,rfl⟩ nr
  | back b => exact (realBack D l al b x p).mp (t b .back rfl)
  | input i =>
    rw [(graph D l al).reduced ok]
    intro a c
    have nr:=c.1
    rcases (input D l al i a).mp c with ⟨rfl,_⟩|⟨b,rfl,_⟩
    · exact (proj b₀ (.input i)).mpr (t b₀ (.input i) rfl) _ ⟨.post,rfl⟩ nr
    · exact (proj b (.input i)).mpr (t b (.input i) rfl) _ ⟨.back,rfl⟩ nr

theorem depthPostAll :
    (graph D l al).horizon .post=if ∃ b, ∀ i, D b i=false then 2 else 1 := by
  split
  · next z =>
    obtain ⟨b,w⟩:=z
    have small : (graph D l al).horizon .post≤2 := by
      apply ((graph D l al).depth _ _).mpr
      refine ⟨by decide,?_,?_⟩
      · intro i;cases i <;> simp [graph,dist]
      · intro i _;cases i <;> simp [graph,dist]
    have big:=((graph D l al).at_depth .post).2.2 (.back b)
        ((postAll D l al _).mpr (.inr ⟨b,rfl,w⟩))
    change 1<(graph D l al).horizon .post at big
    omega
  · next z =>
    apply depthPost D l al
    intro b
    apply Classical.byContradiction
    exact fun h=>z ⟨b,fun i=>by grind⟩

end WM.Returns
#print axioms WM.Returns.postAll
#print axioms WM.Returns.syncAll
#print axioms WM.Returns.depthPostAll

