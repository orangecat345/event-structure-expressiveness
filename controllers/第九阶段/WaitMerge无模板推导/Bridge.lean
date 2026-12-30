import Geometry
namespace WM.Cube
open Chart
variable {n d : Nat} {e : Word n}

def OneFlip {m : Nat} (M : Machine e (Word m)) :=
  ∀ s x a, M.live s x → Enabled e s a → Adj x (M.update x a)

/-- An indexed interval of independent enabled events. -/
structure Interval (e : Word n) (d : Nat) where
  obs : Word d → State (Fin n)
  inj : Function.Injective obs
  act : Fin d → Act (Fin n)
  legal : ∀ x i, x i=false → Enabled e (obs x) (act i)
  finish : obs (top d)=full

/-- One code per subset within this interval. No cross-interval
    uniqueness requirement is imposed. -/
structure Table {m : Nat} (M : Machine e (Word m)) (r : Interval e d) where
  atSet : Word d → Word m
  live : ∀ x, M.live (r.obs x) (atSet x)
  take : ∀ x i, x i=false → atSet (flip i x) = M.update (atSet x) (r.act i)

namespace Table
variable {m : Nat} {M : Machine e (Word m)} {r : Interval e d}

def chart (a : Table M r) (one : OneFlip M) : Chart d m where
  key := a.atSet
  inj := by
    intro x y eq
    exact r.inj (M.unique (a.live x) (by rw [eq];exact a.live y))
  step := by
    intro x i
    have step : ∀ y, y i=false → Adj (a.atSet y) (a.atSet (flip i y)) := by
      intro y hy
      rw [a.take y i hy]
      exact one _ _ _ (a.live y) (r.legal y i hy)
    cases h : x i
    · exact step x h
    · simpa using reverse (step (flip i x) (by simp [h]))

theorem commonTop (a b : Table M r) {s t} (eq : a.atSet s=b.atSet t) :
    a.atSet (top d)=b.atSet (top d) := by
  have st:=r.inj (M.unique (a.live s) (by rw [eq];exact b.live t))
  subst t
  have aux : ∀ (l : List (Fin d)) (x : Word d),
      (∀ i, x i=false → i∈l) → a.atSet x=b.atSet x → a.atSet (top d)=b.atSet (top d) := by
    intro l
    induction l with
    | nil =>
      intro x h same
      have he : x=top d := by
        funext j
        cases hj : x j with
        | false => exact False.elim (List.not_mem_nil (h j hj))
        | true => rfl
      exact he ▸ same
    | cons i l ih =>
      intro x h same
      cases hi : x i with
      | false =>
        refine ih (flip i x) ?_ (by rw [a.take _ _ hi,b.take _ _ hi,same])
        intro j hj
        have ne : j≠i := by intro e;subst j;simp [hi] at hj
        exact (List.mem_cons.mp (h j (by simpa [away ne] using hj))).resolve_left ne
      | true =>
        refine ih x ?_ same
        intro j hj
        exact (List.mem_cons.mp (h j hj)).resolve_left (by intro e;subst j;simp [hi] at hj)
  exact aux (List.finRange d) s (fun i _ => List.mem_finRange i) eq
end Table

def freeInterval (e : Word n) : Interval e n where
  obs := free
  inj := fun _ _ h => congrArg State.got h
  act := .input
  legal := fun _ _ h => ⟨h,Or.inl rfl⟩
  finish := rfl

/-- No minimal-size one-flip implementation can merge all input orders.
    Look only at free rounds where the old return is taken immediately. -/
theorem priceOfOrder (hn : 0<n) (M : Machine e (Word (n+1))) (one : OneFlip M)
    (a b : Table M (freeInterval e))
    (start : b.atSet (origin n)=M.update (M.update (a.atSet (top n)) .post) .back) : False := by
  let w := M.update (a.atSet (top n)) .post
  have active : M.live full (a.atSet (top n)) := a.live _
  have fire : Enabled e full .post := by simp [Enabled,full,free]
  have busy : M.live wait0 w := M.move active fire
  have different : ∀ c : Table M (freeInterval e), ¬Hit (c.chart one) w := by
    rintro c ⟨s,hw⟩
    have v : M.live (free s) w := hw ▸ c.live s
    have bad := congrArg State.busy (M.unique v busy)
    contradiction
  refine noSerial hn (a.chart one) (b.chart one) w (fun _ _ eq => a.commonTop b eq)
    (different a) (different b) (one _ _ _ active fire) ?_
  change Adj w (b.atSet _)
  rw [start]
  exact one _ _ .back busy rfl

def allOpen (n : Nat) : Word n := fun _ => true
def decode (s : Word (n+1)) : State (Fin n) := ⟨fun i => s i.succ,!(s 0)⟩
def ahead (n : Nat) : Interval (allOpen n) (n+1) where
  obs := decode
  inj := by
    intro s t eq
    funext i
    cases i using Fin.cases with
    | zero => simpa [decode] using congrArg State.busy eq
    | succ j => exact congrFun (congrArg State.got eq) j
  act := Fin.cases (motive:=fun _ => Act (Fin n)) .back .input
  legal := by
    intro s i v
    cases i using Fin.cases with
    | zero => simp [Enabled,decode,v]
    | succ j => simp [Enabled,decode,v,allOpen]
  finish := rfl

theorem atTop (s : Word (n+1)) :
    Enabled (allOpen n) (decode s) .post ↔ s=top (n+1) := by
  constructor
  · intro h
    funext i
    cases i using Fin.cases with
    | zero => simpa [decode,top] using h.2
    | succ j => exact h.1 j
  · rintro rfl; simp [Enabled,decode,top]

/-- Two consecutive fully open intervals cover every word. A post is
    enabled at exactly the two consensus patterns. Its physical transition
    always toggles the same single coordinate j. -/
theorem fromBehavior (hn : 0<n) (M : Machine (allOpen n) (Word (n+2))) (one : OneFlip M)
    (a b : Table M (ahead n))
    (start : b.atSet (origin (n+1))=M.update (a.atSet (top (n+1))) .post) :
    ∃ j, (∀ x, M.allow x .post ↔ trigger (a.atSet (origin (n+1))) j x) ∧
          (∀ x, M.allow x .post → M.update x .post = flip j x) := by
  let A := a.chart one
  let B := b.chart one
  have h : 2≤n+1 := by omega
  have firing : ∀ c : Table M (ahead n), M.live full (c.atSet (top (n+1))) :=
    fun c => c.live (top (n+1))
  have p : Enabled (allOpen n) full .post := by simp [Enabled,full,free]
  have edge : Adj (A.key (top (n+1))) (B.key (origin (n+1))) := by
    change Adj _ (b.atSet _)
    rw [start]
    exact one _ _ _ (firing a) p
  obtain ⟨j,fa,fb,step,truth⟩ := geometricConsensus h A B (fun _ _ eq => a.commonTop b eq) edge
  have total : ∀ x, Hit A x ∨ Hit B x := by
    intro x; rw [fa,fb];exact Classical.em _
  have active : ∀ x, M.allow x .post ↔ x=A.key (top (n+1)) ∨ x=B.key (top (n+1)) := by
    intro x
    constructor
    · intro yes
      rcases total x with ⟨s,rfl⟩|⟨s,rfl⟩
      · exact Or.inl (congrArg A.key ((atTop s).mp ((M.correct (a.live s) .post).mp yes)))
      · exact Or.inr (congrArg B.key ((atTop s).mp ((M.correct (b.live s) .post).mp yes)))
    · rintro (rfl|rfl)
      · exact (M.correct (firing a) .post).mpr p
      · exact (M.correct (firing b) .post).mpr p
  refine ⟨j,fun x => (active x).trans (truth x).symm,?_⟩
  intro x hx
  rcases (active x).mp hx with rfl|rfl
  · exact start.symm.trans step
  · have off : ¬Hit B (M.update (B.key (top (n+1))) .post) := by
      rintro ⟨s,eq⟩
      have eq0 : decode s=wait0 :=
        M.unique (b.live s) (by change M.live wait0 (B.key s);rw [eq];exact M.move (firing b) p)
      have low : s=origin (n+1) := (ahead n).inj eq0
      have spin : Adj (B.key (top (n+1))) (B.key (origin (n+1))) := by
        rw [←low,eq];exact one _ _ _ (firing b) p
      exact directApart h B B (fun _ _ _ => rfl) spin s s rfl
    have fg : ∀ y,Hit B y ↔ y j=B.key (origin (n+1)) j := by
      intro y
      have v := (fb _).mp (show Hit B (B.key (origin (n+1))) from ⟨_,rfl⟩)
      rw [fb]
      cases va : A.key (origin (n+1)) j <;> cases vb : B.key (origin (n+1)) j <;> simp_all
    exact outside ⟨_,rfl⟩ off (one _ _ _ (firing b) p) fg
end WM.Cube
#print axioms WM.Cube.priceOfOrder
#print axioms WM.Cube.fromBehavior

