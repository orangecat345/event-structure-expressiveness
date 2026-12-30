import OrbitOwner
import OrbitAttain
namespace WM.Orbit
open scoped Classical
open WM.Lag WM.Returns
namespace Fan
variable {J K : Type} [DecidableEq J] [DecidableEq K] {m : Nat}
    {D : K → J → Bool} {l : List (Ev J K)} {al : ∀ a, a∈l}
variable (B : Board (graph D l al) m) (big : spare (Ev J K)) (small : sharp B)
    (two : ∃ x y : K, x≠y)

theorem unitAll (D : K → J → Bool) (l : List (Ev J K)) (al : ∀ a, a∈l)
    (j : Ev J K) : (graph D l al).one j := by
  intro i v
  cases j with
  | input x =>
    rcases (input D l al _ _).mp v with ⟨rfl,_⟩|⟨b,rfl,d⟩ <;> simp [graph,dist, *]
  | post =>
    rcases (postAll D l al _).mp v with ⟨a,rfl⟩|⟨a,rfl,_⟩ <;> simp [graph,dist]
  | back b =>
    rw [(back D l al b _).mp v]
    simp [graph,dist]

structure Obligations (B : Board (graph D l al) m) : Prop where
  injective : Function.Injective (owner B)
  flips : ∀ {x i}, fit (graph D l al) x → (graph D l al).ready x i →
    B.dir x i=owner B i
  wires : ∀ j k, k ∈ B.pins j ↔ k=owner B j ∨ ∃ i, (graph D l al).cover i j ∧ k=owner B i
  code : ∀ {x}, fit (graph D l al) x → ∀ i, delta B i x=x i%2
  unused : ∀ {x}, fit (graph D l al) x → ∀ k, (∀ j, k≠owner B j) →
    B.code x k=B.code (fun _ => 0) k
  gate : ∀ {x}, fit (graph D l al) x → ∀ j, (graph D l al).ready x j ↔
    ∀ i, (graph D l al).cover i j → (delta B j x - delta B i x)%2=
      ((graph D l al).d i j-1)%2

include two in
/-- Any number of inputs, at least two returns, arbitrary release sets,
    no bit ownership assumption. The reset may precede all first returns. -/
theorem totalLaw (start : J) (R : Ev J K → List (Ev J K))
    (g : ∀ j, Incident (graph D l al) j (R j)) :
    (∃ C : Board (graph D l al) l.length, tariff C l=base R l) ∧
    (∀ n, ∀ C : Board (graph D l al) n, base R l ≤ tariff C l ∧
       (tariff C l≤base R l → Obligations C)) := by
  refine ⟨attain R g (unitAll D l al) l al,?_⟩
  intro n C
  have b:=enough start two.choose
  obtain ⟨lower,q⟩:=everySharp C b R g l al
  refine ⟨lower,fun le => ?_⟩
  have sh : sharp C := fun j => ⟨R j,g j,Nat.le_of_eq (q le j).2⟩
  have f:=every C b sh two
  have inj:=apart C b sh two
  exact ⟨inj,fun v r => dedicatedMove C b f v r,dedicatedRead C b sh f,
    fun v => phase C b f inj v,fun v => untouched C b f v,
    fun v => consensus C b f inj (unitAll D l al) v⟩
end Fan
end WM.Orbit
#print axioms WM.Orbit.Fan.unitAll
#print axioms WM.Orbit.Fan.totalLaw

