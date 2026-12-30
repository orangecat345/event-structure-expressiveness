import Bridge
import Reach

/- Boolean support of permission tests. D may have arbitrarily many bits.
   The turn of an action can depend on the entire current address.
   No pin is identified with an action in the hypotheses. -/
namespace WM.Read
open Cube
abbrev A (n : Nat) := Act (Fin n)
structure Device {n m : Nat} (e : Word n) (M : Machine e (Word m)) where
  gate : A n → Word m → Bool
  right : ∀ {s x}, M.live s x → ∀ j, gate j x = true ↔ Enabled e s j
  pins : A n → List (Fin m)
  distinct : ∀ j, (pins j).Nodup
  localEq : ∀ j x y, (∀ c ∈ pins j, x c = y c) → gate j x = gate j y
  dir : Word m → A n → Fin m
  step : ∀ {s x j}, M.live s x → Enabled e s j →
    M.update x j = flip (dir x j) x

variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable (D : Device e M) (j : A n)

def Tiny := (D.pins j).length = 2
def Sensitive := ∀ (x : Word m) c, c ∈ D.pins j → D.gate j (flip c x) ≠ D.gate j x
def Across (v : Bool) := ∃ (x y : Word m), D.gate j x = v ∧ D.gate j y = v ∧
  ∀ i ∈ D.pins j, x i ≠ y i

theorem pin {u v : Word m} {c : Fin m} (ed : v=flip c u)
    (test : D.gate j u ≠ D.gate j v) : c ∈ D.pins j := by
  apply Classical.byContradiction
  intro no
  apply test
  apply D.localEq
  intro i hi
  have ne : i≠c := fun eq => no (eq ▸ hi)
  rw [ed,away ne]

theorem changed {u v : Word m} {c : Fin m} (s : Sensitive D j) (ed : v=flip c u)
    (eq : D.gate j u = D.gate j v) : c ∉ D.pins j := by
  intro h
  rw [ed] at eq
  exact s _ c h eq.symm

theorem two {L : List (Fin m)} {a b} (mem : a ∈ L) (mem' : b ∈ L) (ne : a ≠ b) :
    2 ≤ L.length :=
  List.Nodup.length_le_of_subset (l₁:=[a,b]) (by simp [ne]) (by simp [mem,mem'])

theorem pair {a b} (t : Tiny D j) (h : a ∈ D.pins j) (k : b ∈ D.pins j)
    (ne : a ≠ b) : ∀ c ∈ D.pins j, c=a ∨ c=b := by
  intro c hc
  by_cases ca : c=a
  · exact .inl ca
  by_cases cb : c=b
  · exact .inr cb
  have v : [a,b,c].length ≤ (D.pins j).length :=
    List.Nodup.length_le_of_subset (by simp [ne,Ne.symm ca,Ne.symm cb]) (by simp [h,k,hc])
  rw [show (D.pins j).length=2 from t] at v
  contradiction

theorem twoEdges {a b : Fin m} {x y z : Word m} {v : Bool} (t : Tiny D j)
    (xy : y=flip a x) (yz : z=flip b y) (ne : a ≠ b)
    (gx : D.gate j x = v) (gy : D.gate j y ≠ v) (gz : D.gate j z = v) :
    Across D j v := by
  have ha := pin D j xy (by rw [gx];exact Ne.symm gy)
  have hb := pin D j yz (by rw [gz];exact gy)
  refine ⟨x,z,gx,gz,?_⟩
  intro i hi
  rcases pair D j t ha hb ne i hi with rfl|rfl <;>
    simp [yz,xy,Cube.flip,ne,Ne.symm ne]

/-- Once a binary support takes v on an opposite pair, both ends of
    every edge along a read coordinate cannot have value !v. -/
theorem adjacent {v : Bool} (t : Tiny D j) (p : Across D j v)
    {x y : Word m} {a : Fin m} (ha : a ∈ D.pins j) (ed : y=flip a x)
    (gx : D.gate j x ≠ v) : D.gate j y = v := by
  obtain ⟨u,w,gu,gw,op⟩ := p
  obtain ⟨b,hb,ne⟩ : ∃ b ∈ D.pins j, a ≠ b := by
    by_cases h : ∀ b ∈ D.pins j, a=b
    · have sub : D.pins j ⊆ [a] := fun _ hu => List.mem_singleton.mpr (h _ hu).symm
      have le:=(D.distinct j).length_le_of_subset sub
      rw [show (D.pins j).length=2 from t] at le
      contradiction
    · simpa using h
  have work : ∀ z, D.gate j z = v → x b = z b → D.gate j y = v := by
    intro z gz eq
    have d : x a ≠ z a := by
      intro ea
      apply gx
      rw [← gz]
      apply D.localEq
      intro c hc
      rcases pair D j t ha hb ne c hc with rfl|rfl <;> assumption
    rw [← gz]
    apply D.localEq
    intro c hc
    rcases pair D j t ha hb ne c hc with rfl|rfl
    · rw [ed,atI]
      cases g : x c <;> cases k : z c <;> simp_all
    · rwa [ed,away (Ne.symm ne)]
  by_cases eq : x b=u b
  · exact work u gu eq
  · exact work w gw (by
      have k:=op b hb
      cases r : x b <;> cases s : u b <;> cases z : w b <;> simp_all)

theorem linear (t : Tiny D j) (p : Across D j false) (q : Across D j true) :
    Sensitive D j := by
  intro x c hc
  cases h : D.gate j x
  · rw [adjacent D j t q hc rfl (by simp [h])]; decide
  · rw [adjacent D j t p hc rfl (by simp [h])]; decide

end WM.Read
#print axioms WM.Read.linear
