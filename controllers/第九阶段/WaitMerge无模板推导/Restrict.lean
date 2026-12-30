import Floor
namespace WM.Lag.Net
open scoped Classical
variable {I : Type} [DecidableEq I] (N : Net I)

variable {J : Type} [DecidableEq J]
def induced (l : List J) (all' : ∀ a, a ∈ l) (f : J → I)
    (inj : Function.Injective f) : Net J where
  names := l
  all := all'
  d u v := N.d (f u) (f v)
  zero _ := N.zero _
  pos _ _ := N.pos _ _
  tri _ _ _ := N.tri _ _ _
  live _ _ ne := N.live _ _ (fun h => ne (inj h))

variable (l : List J) (al : ∀ a, a ∈ l) (f : J → I) (inj : Function.Injective f)
def image (i : I) := ∃ a, f a=i

omit [DecidableEq I] [DecidableEq J] in
theorem sub_valid {x : Counts I} (v : N.valid x) :
    (N.induced l al f inj).valid (x ∘ f) := fun _ _ => v _ _

omit [DecidableEq I] [DecidableEq J] in
theorem sub_ready (x : Counts I) (a : J) :
    (N.induced l al f inj).ready (x ∘ f) a ↔ N.projected (image f) x (f a) := by
  constructor
  · rintro p i ⟨b,rfl⟩ ne
    exact p b (fun e => ne (congrArg f e))
  · exact fun p b ne => p _ ⟨b,rfl⟩ (fun eq => ne (inj eq))

include inj in
theorem sub_step {x : Counts I} {a : J}
    (p : N.projected (image f) x (f a)) :
    step (N.liftStep x (f a)) (f a) ∘ f = step (x ∘ f) a := by
  funext b
  have e:=N.lift_frozen.mpr p (f b) ⟨b,rfl⟩
  by_cases r : b=a
  · subst b
    simp [step,e]
  · have t : f b ≠ f a := fun w => r (inj w)
    simp [step,t,r,e]

theorem sub_complete {x : Counts I} {z : Counts J} (v : N.valid x)
    (path : (N.induced l al f inj).Walk (x ∘ f) z) :
    ∃ y, N.Walk x y ∧ y ∘ f=z := by
  generalize e : x ∘ f=w at path
  induction path generalizing x with
  | refl => exact ⟨_,.refl,e⟩
  | @add w z a r tail ih =>
    subst w
    have p:=(N.sub_ready l al f inj x a).mp r
    have y:=N.lift_valid v (f a)
    have g:=N.lift_ready x (f a)
    obtain ⟨u,pa,eq⟩:=ih ((N.step_valid y).mpr g) (N.sub_step f inj p)
    have first:=N.more v y (N.lift_ge x (f a))
    have compose {b c d : Counts I} (m : N.Walk b c) (n : N.Walk c d) : N.Walk b d := by
      induction m with
      | refl => exact n
      | add r _ k => exact .add r (k n)
    exact ⟨u,compose first (.add g pa),eq⟩

theorem sub_sound {x y : Counts I} (v : N.valid x) (h : N.Walk x y) :
    (N.induced l al f inj).Walk (x ∘ f) (y ∘ f) :=
  (N.induced l al f inj).more (N.sub_valid l al f inj v)
    (N.sub_valid l al f inj (N.walk_valid h v)) (fun a => N.walk_up h (f a))

theorem common_table (M : Net I)
    (h : ∀ x, N.Walk (fun _ => 0) x ↔ M.Walk (fun _ => 0) x) (i j : I) :
    N.d i j = M.d i j := by
  have le (P Q : Net I) (g : ∀ x, P.Walk (fun _ => 0) x → Q.Walk (fun _ => 0) x) :
      P.d i j ≤ Q.d i j := by
    obtain ⟨y,w,ni,nj⟩:=(P.avoidance (x:=fun _ => 0)
      (fun a b => by simpa using P.pos a b) i j).2
    have r:=Q.walk_valid (g y w) (fun a b => by simpa using Q.pos a b) i j
    omega
  exact Int.le_antisymm (le N M (fun x => (h x).mp)) (le M N (fun x => (h x).mpr))

include inj in
/-- Even the endpoint counts alone fix all directed distances. -/
theorem factor (M : Net J) :
    (∀ z, (∃ y, N.Walk (fun _ => 0) y ∧ y ∘ f=z) ↔ M.Walk (fun _ => 0) z) ↔
    ∀ i j, N.d (f i) (f j)=M.d i j := by
  let L:=N.induced M.names M.all f inj
  have exactProj (z : Counts J) :
      (∃ y, N.Walk (fun _ => 0) y ∧ y ∘ f=z) ↔ L.Walk (fun _ => 0) z := by
    constructor
    · rintro ⟨y,path,rfl⟩
      exact N.sub_sound M.names M.all f inj (fun a b => by simpa using N.pos a b) path
    · exact fun h => N.sub_complete M.names M.all f inj
        (x:=fun _ => 0) (fun a b => by simpa using N.pos a b) h
  constructor
  · intro h
    exact L.common_table M (fun z => (exactProj z).symm.trans (h z))
  · intro h z
    rw [exactProj]
    have eq : L=M := by
      cases M
      simp only [L,induced]
      congr
      exact funext (fun i => funext (h i))
    rw [eq]

end WM.Lag.Net
#print axioms WM.Lag.Net.sub_ready
#print axioms WM.Lag.Net.sub_step
#print axioms WM.Lag.Net.sub_complete
#print axioms WM.Lag.Net.sub_sound
#print axioms WM.Lag.Net.common_table
#print axioms WM.Lag.Net.factor

