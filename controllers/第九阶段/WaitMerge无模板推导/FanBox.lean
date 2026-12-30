import WaitProfile
import Box
namespace WM.Returns
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J B : Type} [DecidableEq J] [DecidableEq B] (D : B → J → Bool)

variable (l : List (Ev J B)) (al : ∀ a, a ∈ l)
    (pos : ∀ b, ∃ i, D b i=true)

include pos in
theorem depthPost :
    (graph D l al).horizon .post=1 := by
  have a:=((graph D l al).at_depth .post).1
  have b : (graph D l al).horizon .post≤1 := by
    apply ((graph D l al).depth _ _).mpr
    refine ⟨by decide,?_,?_⟩
    · intro i;cases i <;> simp [graph,dist]
    · intro i c
      obtain ⟨k,rfl⟩:=(post D l al pos i).mp c
      simp [graph,dist]
  omega

theorem depthBack (b : B) :
    (graph D l al).horizon (.back b)=1 := by
  have a:=((graph D l al).at_depth (.back b)).1
  have q : (graph D l al).horizon (.back b)≤1 := by
    apply ((graph D l al).depth _ _).mpr
    refine ⟨by decide,?_,?_⟩
    · intro i;cases i <;> simp [graph,dist] <;> grind
    · intro i c
      rw [(back D l al b i).mp c]
      simp [graph,dist]
  omega

theorem depthInput (i : J) :
    (graph D l al).horizon (.input i)=2 := by
  let G:=graph D l al
  have q : G.horizon (.input i)≤2 := by
    apply (G.depth _ _).mpr
    refine ⟨by decide,?_,?_⟩
    · intro j;cases j <;> simp [G,graph,dist] <;> grind
    · intro j c
      rcases (input D l al i j).mp c with ⟨rfl,_⟩|⟨b,rfl,g⟩ <;> simp_all [G,graph,dist]
  have prev:= (G.at_depth (.input i)).2.2
  have t : 1<G.horizon (.input i) := by
    by_cases s : ∃ b, D b i=true
    · obtain ⟨b,h⟩:=s
      have a:=prev (.back b) ((input D l al i _).mpr (.inr ⟨b,rfl,h⟩))
      simpa only [G,graph,dist,h,ite_true] using a
    · have h : ∀ b,D b i=false:=by grind
      exact prev .post ((input D l al i _).mpr (.inl ⟨rfl,h⟩))
  change G.horizon (.input i)=2
  omega

end WM.Returns
#print axioms WM.Returns.depthPost
#print axioms WM.Returns.depthBack
#print axioms WM.Returns.depthInput

