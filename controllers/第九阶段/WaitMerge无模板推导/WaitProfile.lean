import FanSync
namespace WM.Returns
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J B : Type} [DecidableEq J] [DecidableEq B] (D : B → J → Bool)

noncomputable def bill (keys : List J) (rows : Taps.Rows J) (s : List J) :=
   keys.countP (fun i=>decide (i∉s)) + rows.countP (Taps.absent s)

noncomputable def stalled (items : List (Ev J B)) (g : Net (Ev J B))
    (x : Counts (Ev J B)) :=
   items.countP (fun a=>decide (g.before x a .post))

private theorem monotone {A : Type} (p q : A → Bool) (h : ∀ a, p a=true → q a=true)
    (l : List A) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.countP_cons,List.countP_cons]
    have :=h x
    split <;> split <;> grind

variable (l : List (Ev J B)) (al : ∀ a, a ∈ l)

theorem attained (keys : List J) (bs : List B) (s : List J) :
    let G:=graph D l al
    let items:= (keys.map (Ev.input (B:=B))) ++ bs.map Ev.back
    let peak:=bill keys (bs.map D) s
    (∃ x, G.Walk (fun _=>0) x ∧ G.projected (watching s) x .post ∧
      stalled items G x=peak) ∧
    (∀ y, G.valid y → G.projected (watching s) y .post → stalled items G y≤peak) := by
  let G:=graph D l al
  let items:= (keys.map (Ev.input (B:=B))) ++ bs.map Ev.back
  let u:=fun a=>decide (G.miss (watching s) .post a)
  have cert : items.countP u=bill keys (bs.map D) s := by
    unfold items bill
    rw [List.countP_append,List.countP_map,List.countP_map,List.countP_map]
    congr 1
    · apply List.countP_congr
      intro i _
      simp [u,G,missing_input]
    · apply List.countP_congr
      intro b _
      simp [u,G,missing_back]
  constructor
  · obtain ⟨x,w,c,e⟩:=G.simultaneous (watching s) .post
    refine ⟨_,w,c,?_⟩
    apply Eq.trans _ cert
    apply List.countP_congr
    intro i _
    simp [u]
    exact e i
  · intro y v p
    rw [←cert]
    apply monotone
    intro i h
    exact decide_eq_true (G.missed v p (of_decide_eq_true h))

/-- Equal observed worst-case counts, including the cost of the hidden
    registrations themselves. Only the anonymous return rows are unknown. -/
def fixes (n m l u k : Nat) (keys : List (Fin n)) :=
  ∀ r t, Taps.feasible n m l u r → Taps.feasible n m l u t →
    (∀ s : List (Fin n), s.length≤k → bill keys r s=bill keys t s) → r.Perm t

theorem classification (n m l u k : Nat) (lu : l≤u) (keys : List (Fin n)) :
    fixes n m l u k keys ↔ m<2^k ∨ n-l≤k ∨ u≤k := by
  rw [←Taps.classification n m l u k lu]
  unfold fixes Taps.determines Taps.equal
  simp [bill]

end WM.Returns
#print axioms WM.Returns.attained
#print axioms WM.Returns.classification

