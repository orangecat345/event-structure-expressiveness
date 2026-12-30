import Lag

namespace WM.Lag.Net
variable {I : Type} [DecidableEq I] (N : Net I)

include N in
omit [DecidableEq I] in
/-- A common integer translation puts any finite difference potential
    in the forward cone from reset, without changing readiness. -/
theorem offset (x : Counts I) :
    ∃ n : Int, ∀ i, 0 ≤ x i + n := by
  have aux (s : List I) : ∃ n : Int, ∀ i ∈ s, 0 ≤ x i + n := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨z,h⟩:=ih
      refine ⟨max z (-x a),?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · subst i; omega
      have :=h i e
      omega
  obtain ⟨n,h⟩:=aux N.names
  exact ⟨n,fun i => h i (N.all i)⟩

theorem translate {x : Counts I} (v : N.valid x) :
    ∃ n : Int, N.Walk (fun _ => 0) (fun i => x i + n) := by
  obtain ⟨b,g⟩:=N.offset x
  refine ⟨b,N.reach ?_ g⟩
  intro i j
  have :=v i j
  change x j + b - (x i + b) ≤ N.d i j
  omega

theorem walk_valid {x y : Counts I} (h : N.Walk x y) (v : N.valid x) :
    N.valid y := by
  induction h with
  | refl => exact v
  | add r _ ih => exact ih ((N.step_valid v).mpr r)

def low (j : I) : Counts I := fun i => if i=j then 0 else 1-N.d i j
def hold (i j : I) : Counts I := fun k => if k=i then N.low j k - 1 else N.low j k
def high (j : I) : Counts I := fun k => min (N.low j k + 1) (N.d j k)

theorem low_valid (j : I) : N.valid (N.low j) := by
  intro u v
  have a:=N.tri u v j
  have b:=N.zero j
  by_cases uj : u=j
  · subst u
    by_cases vj : v=j
    · subst v
      omega
    have:=N.live v j vj
    simp [low,vj]
    omega
  · by_cases vj : v=j
    · subst v
      simp [low,uj]
      omega
    simp [low,uj,vj]
    omega

theorem low_ready (j : I) : N.ready (N.low j) j := by
  intro i ij
  simp [low,ij]
  omega

theorem hold_valid {i j : I} (c : N.cover i j) :
    N.valid (N.hold i j) := by
  intro u v
  have ij:=c.1
  have a:=N.low_valid j u v
  by_cases ui : u=i
  · subst u
    by_cases vi : v=i
    · subst v
      simp [N.zero]
    by_cases vj : v=j
    · subst v
      simp [hold,low,Ne.symm ij,ij]
      omega
    have :=c.2 v vi vj
    simp [hold,low,vi,vj,ij]
    omega
  · by_cases vi : v=i
    · subst v
      simp only [hold,ui,ite_true,ite_false]
      omega
    simpa [hold,ui,vi] using a

theorem hold_off {i j : I} (c : N.cover i j) : ¬ N.ready (N.hold i j) j := by
  intro h
  have t:=h i c.1
  simp [hold,low,c.1,Ne.symm c.1] at t
  omega

theorem unlock {i j : I} (c : N.cover i j) :
    N.ready (N.hold i j) i ∧ step (N.hold i j) i = N.low j := by
  have a : step (N.hold i j) i = N.low j := by
    funext k
    by_cases b : k=i <;> simp [step,hold,b]
  refine ⟨(N.step_valid (N.hold_valid c)).mp ?_,a⟩
  rw [a]
  exact N.low_valid j

/-- Even unrestricted functions of the *exact* visible counters must
    include each cover predecessor. -/
theorem required {i j : I} (c : N.cover i j) (read : I → Prop)
    (ok : ∀ x y, N.valid x → N.valid y → (∀ k, read k → x k=y k) →
       (N.ready x j ↔ N.ready y j)) : read i := by
  apply Classical.byContradiction
  intro bad
  have a:=ok _ _ (N.hold_valid c) (N.low_valid j) (by
    intro k r
    have ki : k≠i := fun e => bad (e ▸ r)
    simp [hold,ki])
  exact N.hold_off c (a.mpr (N.low_ready j))

theorem reachable_required {i j : I} (c : N.cover i j) :
    ∃ x, N.Walk (fun _ => 0) x ∧ N.ready x i ∧ ¬ N.ready x j ∧ N.ready (step x i) j := by
  obtain ⟨b,g⟩:=N.translate (N.hold_valid c)
  let h:=N.hold i j
  have shift (x : Counts I) (k : I) :
      N.ready (fun u => x u + b) k ↔ N.ready x k := by
    have sub (u z : I) : x u + b - (x z + b)=x u - x z := by omega
    simp [ready,sub]
  refine ⟨_,g,(shift h i).mpr (N.unlock c).1,
    fun a => N.hold_off c ((shift h j).mp a),?_⟩
  have eq : step (fun u => h u + b) i = fun u => step h i u + b := by
    funext u
    by_cases z : u=i <;> simp [step,z] <;> omega
  change N.ready (step (fun u => h u + b) i) j
  rw [eq,shift]
  unfold h
  rw [(N.unlock c).2]
  exact N.low_ready j

theorem high_valid (j : I) : N.valid (N.high j) := by
  intro u v
  have a:=N.low_valid j u v
  have b:=N.tri j u v
  unfold high
  omega

theorem high_ready (j : I) : N.ready (N.high j) j := by
  intro i ij
  have h:=N.live i j ij
  simp [high,low,ij,N.zero]
  omega

def gate (j : I) (read : I → Prop) (sign : I → Int) :=
  ∀ x, N.valid x → (N.ready x j ↔ ∀ i, read i → (x j-x i)%2=sign i)

def one (j : I) := ∀ i, N.cover i j → N.d i j+N.d j i=1

theorem safety {j : I} {read : I → Prop} {sign : I → Int}
    (h : N.gate j read sign) : N.one j := by
  intro i ij
  have sees:=N.required ij (fun k => k=j ∨ read k) (by
    intro x y vx vy eq
    rw [h x vx,h y vy]
    have a:=eq j (Or.inl rfl)
    constructor
    · intro b k r
      rw [←a,←eq k (Or.inr r)]
      exact b k r
    · intro b k r
      rw [a,eq k (Or.inr r)]
      exact b k r)
  have read_i : read i:=sees.resolve_left ij.1
  have a:=(h _ (N.low_valid j)).mp (N.low_ready j) i read_i
  have b:=(h _ (N.high_valid j)).mp (N.high_ready j) i read_i
  have q:=N.live i j ij.1
  simp [high,low,ij.1,N.zero] at a b
  omega

omit [DecidableEq I] in
theorem realization {j : I} (h : N.one j) :
    N.gate j (fun i => N.cover i j) (fun i => (N.d i j-1)%2) := by
  intro x v
  rw [N.reduced v]
  constructor
  · intro e i c
    have w:=h i c
    have l:=v j i
    have a:=e i c
    change (x j - x i)%2=(N.d i j-1)%2
    omega
  · intro e i c
    have w:=h i c
    have l:=v i j
    have a:=e i c
    change (x j - x i)%2=(N.d i j-1)%2 at a
    omega

theorem reachable_gate {j : I} {read : I → Prop} {sign : I → Int} :
    N.gate j read sign ↔
      ∀ x, N.Walk (fun _ => 0) x → (N.ready x j ↔ ∀ i, read i → (x j-x i)%2=sign i) := by
  constructor
  · intro g x path
    exact g x (N.walk_valid path (fun i k => by simpa using N.pos i k))
  · intro g x v
    obtain ⟨n,t⟩:=N.translate v
    have b:=g _ t
    have sub (u k : I) : x u + n - (x k + n) = x u - x k := by omega
    simpa [ready,sub] using b

theorem classification (j : I) :
    (∃ (read : I → Prop) (sign : I → Int), ∀ x, N.Walk (fun _ => 0) x →
        (N.ready x j ↔ ∀ i, read i → (x j-x i)%2=sign i)) ↔ N.one j := by
  constructor
  · rintro ⟨read,sign,h⟩
    exact N.safety (N.reachable_gate.mpr h)
  · intro h
    exact ⟨_,_,N.reachable_gate.mp (N.realization h)⟩

end WM.Lag.Net
#print axioms WM.Lag.Net.translate
#print axioms WM.Lag.Net.unlock
#print axioms WM.Lag.Net.required
#print axioms WM.Lag.Net.reachable_required
#print axioms WM.Lag.Net.realization
#print axioms WM.Lag.Net.classification

