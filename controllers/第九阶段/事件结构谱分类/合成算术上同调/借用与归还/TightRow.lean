import FaceOrder
namespace Spectrum.History.Counter
namespace Catalytic
open FaceSpectrum
open Classical
noncomputable section

variable {X Y : Type}

def bit (p : Prop) : Nat := if p then 1 else 0

def mass (L : List X) (v : X → Nat) (S : X → Prop) : Nat :=
  (L.map fun x => v x * bit (S x)).sum

def hits (B : List (X → Prop)) (x : X) : Nat :=
  (B.map fun b => bit (b x)).sum

theorem hitsBound (B : List (X → Prop)) (x : X) : hits B x ≤ B.length := by
  induction B with
  | nil => simp [hits]
  | cons b B ih =>
    by_cases e : b x <;> simp [hits,bit,e] at * <;> omega

theorem hitsAll {B : List (X → Prop)} {x : X} (h : B.length ≤ hits B x) :
    ∀ b ∈ B, b x := by
  induction B with
  | nil => simp
  | cons b B ih =>
    have a := hitsBound B x
    by_cases e : b x
    · have g : B.length ≤ hits B x := by
        have : hits (b :: B) x = 1 + hits B x := by simp [hits,bit,e]
        simp only [List.length_cons] at h
        omega
      intro t ht
      rcases List.mem_cons.mp ht with rfl|q
      · exact e
      · exact ih g t q
    · have : hits (b :: B) x = hits B x := by simp [hits,bit,e]
      rw [List.length_cons,this] at h
      exact (Nat.not_succ_le_self _ (Nat.le_trans h a)).elim

theorem tally (L : List X) (v : X → Nat) (B : List (X → Prop)) :
    (B.map (mass L v)).sum = (L.map fun x => v x * hits B x).sum := by
  induction B with
  | nil =>
    induction L with
    | nil => rfl
    | cons x L ih => simp [hits] at *; exact ih
  | cons b B ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [mass,hits,List.map_cons,List.sum_cons,Nat.mul_add] at *
      omega

/-- On a fixed positive context, every contributing slice has full
    one-face mass. All vertices of S, including zero-weight vertices,
    must receive the prescribed integral multiplicity r. -/
structure Row (L : List X) (v : X → Nat) (S : X → Prop)
    (B : List (X → Prop)) (r h : Nat) : Prop where
  contained : ∀ b ∈ B, ∀ x, b x → S x
  covered : ∀ x, S x → r ≤ hits B x
  tight : ∀ x, S x → 0 < v x → hits B x = r
  full : ∀ b ∈ B, mass L v b = h

variable {L : List X} {v : X → Nat} {S : X → Prop}
    {B : List (X → Prop)} {r h : Nat}

theorem rowIdentity (p : Row L v S B r h) :
    B.length * h = r * mass L v S := by
  have flat : (B.map (mass L v)).sum = B.length * h := by
    have a := p.full
    clear p
    induction B with
    | nil => simp
    | cons b B ih =>
      rw [List.map_cons,List.sum_cons,a b (.head _),ih (fun z g => a z (.tail b g)),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [← flat,tally]
  have eq : ∀ x, v x * hits B x = r * (v x * bit (S x)) := by
    intro x
    by_cases g : S x
    · by_cases u : 0 < v x
      · simp [p.tight x g u,bit,g,Nat.mul_comm]
      · simp [show v x = 0 by omega]
    · have a := p.contained
      have nil : hits B x = 0 := by
        clear p flat
        induction B with
        | nil => rfl
        | cons b B ih =>
          have l : ¬b x := fun y => g (a _ (.head _) x y)
          have c := ih (fun z h => a z (.tail b h))
          simp [hits,bit,l] at *
          exact c
      simp [nil,bit,g]
  clear p flat
  induction L with
  | nil => simp [mass]
  | cons x L ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [eq x,ih]

theorem nonemptyRow (p : Row L v S B r h) (u : ∃ x, S x) :
    r ≤ B.length := by
  obtain ⟨x,z⟩ := u
  exact Nat.le_trans (p.covered x z) (hitsBound B x)

theorem priceLine (p : Row L v S B r h) (a : 0 < r) (u : ∃ x, S x) :
    h ≤ mass L v S := by
  apply Nat.le_of_mul_le_mul_left _ a
  rw [← rowIdentity p]
  exact Nat.mul_le_mul_right h (nonemptyRow p u)

theorem equalLine (K : Faces X) (p : Row L v S B r h) (a : 0 < r) (d : 0 < h)
    (u : ∃ x, S x) (cost : mass L v S = h) (faces : ∀ b ∈ B, K.ok b) : K.ok S := by
  have pos := nonemptyRow p u
  have q := rowIdentity p
  rw [cost] at q
  have bound := Nat.le_of_mul_le_mul_right (Nat.le_of_eq q) d
  obtain ⟨b,t⟩ : ∃ b, b ∈ B := by
    cases B with
    | nil => simp at pos; omega
    | cons b B => exact ⟨b,.head _⟩
  exact K.down (faces b t) (fun x m => hitsAll (Nat.le_trans bound (p.covered x m)) b t)

end
end Catalytic
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Catalytic.hitsBound
#print axioms Spectrum.History.Counter.Catalytic.hitsAll
#print axioms Spectrum.History.Counter.Catalytic.tally
#print axioms Spectrum.History.Counter.Catalytic.rowIdentity
#print axioms Spectrum.History.Counter.Catalytic.nonemptyRow
#print axioms Spectrum.History.Counter.Catalytic.priceLine
#print axioms Spectrum.History.Counter.Catalytic.equalLine
