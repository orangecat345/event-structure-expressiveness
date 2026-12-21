import Std

namespace Width

variable {H Q A : Type}

inductive Reach (root : H) (start : Q) (step : H → A → H → Prop)
    (delta : Q → A → Q) : H → Q → Prop
  | init : Reach root start step delta root start
  | next {h q a h'} : Reach root start step delta h q → step h a h' →
      Reach root start step delta h' (delta q a)

def Closed (root : H) (start : Q) (step : H → A → H → Prop)
    (delta : Q → A → Q) (r : H → Q → Prop) : Prop :=
  r root start ∧ ∀ h q a h', r h q → step h a h' → r h' (delta q a)

def Fits (allowed : H → Q → Prop) (w : Nat) (r : H → Q → Prop) : Prop :=
  (∀ h q, r h q → allowed h q) ∧
  ∀ h (codes : Fin (w+1) → Q), (∀ j, r h (codes j)) →
    ∃ i j, i ≠ j ∧ codes i = codes j

theorem least {root : H} {start : Q} {step : H → A → H → Prop}
    {delta : Q → A → Q} {r : H → Q → Prop}
    (hr : Closed root start step delta r) {h q}
    (run : Reach root start step delta h q) : r h q := by
  induction run with
  | init => exact hr.1
  | next _ edge ih => exact hr.2 _ _ _ _ ih edge

-- A closed overapproximation is enough. Extra codes never improve a width cap.
theorem closed_iff (root : H) (start : Q) (step : H → A → H → Prop)
    (delta : Q → A → Q) (allowed : H → Q → Prop) (w : Nat) :
    (∃ r, Closed root start step delta r ∧ Fits allowed w r) ↔
      Fits allowed w (Reach root start step delta) := by
  constructor
  · rintro ⟨r,hr,ha,hb⟩
    exact ⟨fun h q run => ha h q (least hr run),
      fun h codes runs => hb h codes (fun j => least hr (runs j))⟩
  · intro hf
    exact ⟨_, ⟨.init,fun _ _ _ _ run edge => .next run edge⟩, hf⟩

theorem relax {root : H} {start : Q} {step small : H → A → H → Prop}
    {delta : Q → A → Q} {allowed loose : H → Q → Prop} {w : Nat}
    (edges : ∀ h a g, small h a g → step h a g)
    (guards : ∀ h q, allowed h q → loose h q)
    (ok : Fits allowed w (Reach root start step delta)) :
    Fits loose w (Reach root start small delta) := by
  apply (closed_iff _ _ _ _ _ _).mp
  refine ⟨Reach root start step delta,⟨.init,?_⟩,?_,ok.2⟩
  · exact fun _ _ _ _ run edge => .next run (edges _ _ _ edge)
  · exact fun h q run => guards h q (ok.1 h q run)

-- A frozen-coordinate slice argument uses only disjoint capacities.
theorem slice_cost (r k b : Nat) (size : Nat → Nat)
    (packing : (List.range r |>.map size |>.sum) ≤ k)
    (each : ∀ i, i < r → b ≤ size i) : r*b ≤ k := by
  suffices r*b ≤ (List.range r |>.map size |>.sum) from Nat.le_trans this packing
  clear packing
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Nat.succ_mul]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add (ih fun i hi => each i (by omega)) (each r (by omega))

#print axioms least
#print axioms closed_iff
#print axioms relax
#print axioms slice_cost
end Width
