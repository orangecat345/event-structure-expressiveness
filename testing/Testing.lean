import Growth

namespace Testing

-- Y uses a=0 (the private action), b=1, c=2.
def step (q e : Nat) : Nat :=
  match e with
  | 0 => if q == 0 then 2 else 3
  | 1 => if q == 0 then 2 else if q == 1 then 3 else
         if q == 2 then 4 else if q == 3 then 2 else 0
  | _ => if q == 2 then 0 else if q == 3 then 4 else 2

def guard (q e : Nat) : Bool :=
  match e with
  | 0 => q != 2 && q != 3
  | 1 => true
  | _ => q >= 2

def words : List (List Nat) :=
  [[],[0],[1],[0,1],[0,2],[1,2],[0,1,2],[0,2,1],[1,2,0]]

def verify (w : List Nat) : Bool :=
  let q := w.foldl step 0
  let r := w.foldl step 1
  q < 5 && r < 5 && q != r &&
    [q,r].all fun s => [0,1,2].all fun e =>
      w.contains e || (guard s e == words.contains (w ++ [e]))

theorem pair :
    words.all verify = true ∧
    [0,1,2].foldl step 0 = [0,2,1].foldl step 0 ∧
    [0,1,2].foldl step 1 = [0,2,1].foldl step 1 := by decide

-- Root E, b B, a x, ab b(x), ac c(x). Other prefixes of a
-- preceding serial experiment are excluded from E,B,U.
theorem lower {Q : Type} [DecidableEq Q] (E B U F : List Q)
    (b c : Q → Q) (ga gc : Q → Bool) (k : Nat)
    (root : ∀ z ∈ E, gc z = false ∧ b z ∈ B)
    (afterB : ∀ z ∈ B, ga z = false ∧ ga (c z) = true)
    (endpoints : F.Nodup)
    (realize : ∀ f ∈ F, ∃ x,
      gc x = true ∧ gc (b x) = true ∧
      (x ∈ E ∨ x ∈ B ∨ x ∈ U) ∧
      (b x ∈ E ∨ b x ∈ B ∨ b x ∈ U) ∧
      (c x ∈ E ∨ c x ∈ B ∨ c x ∈ U) ∧
      c (b x) = b (c x) ∧ f = c (b x))
    (eSize : k ≤ E.length) (bSize : k ≤ B.length) (fSize : k ≤ F.length) :
    5*k ≤ 2*(E.length + B.length + U.length) := by
  have apart : ∀ d ∈ B, c d ∉ B := by
    intro d hd h
    have u := (afterB d hd).2
    rw [(afterB _ h).1] at u
    contradiction
  have sep : ∀ d ∈ B, ∀ e ∈ E, c d ≠ b e := by
    intro d hd e he eq
    exact apart d hd (eq.symm ▸ (root _ he).2)
  apply RecordGrowth.amplification E B U F c b k sep apart endpoints _ eSize bSize fSize
  intro f hf
  obtain ⟨x,hx,hz,mx,mz,mt,comm,eq⟩ := realize f hf
  have cut (u : Q) (h : gc u = true) (m : u ∈ E ∨ u ∈ B ∨ u ∈ U) :
      u ∈ B ∨ u ∈ U := by
    rcases m with he|ok
    · rw [(root _ he).1] at h
      contradiction
    · exact ok
  exact ⟨x,cut x hx mx,cut _ hz mz,mt,comm,eq⟩

theorem prefixBound (k t a b u pre : Nat) (serial : t*k ≤ pre)
    (h : 5*k ≤ 2*(a+b+u)) :
    t*k+(5*k+1)/2 ≤ pre+a+b+u := by omega

-- The two reference successors disagree on the blind private event r.
-- An actual square can converge only if it splits a reference pre-state.
theorem split {Q : Type} (a b : Q → Q) (r : Q → Bool)
    (X Y : Q → Prop)
    (hx : ∀ u, X u → r (b u) = true)
    (hy : ∀ v, Y v → r (a v) = false)
    (u v : Q) (comm : b u = a v) :
    ¬ X u ∨ ¬ Y v := by
  by_cases x : X u
  · right
    intro y
    have h := hx u x
    rw [comm,hy v y] at h
    contradiction
  · exact .inl x

-- A code in the extra pre-state palette determines its endpoint.
theorem extraImage {Q : Type} (a b : Q → Q) (r side : Q → Bool)
    (X Y : Q → Prop) (hx : ∀ u, X u → r (b u) = true)
    (hy : ∀ v, Y v → r (a v) = false)
    (F U : List Q)
    (reach : ∀ f ∈ F, ∃ u v, b u = f ∧ a v = f ∧
      side u = true ∧ side v = false ∧
      (¬ X u → u ∈ U) ∧ (¬ Y v → v ∈ U)) :
    F ⊆ U.map (fun x => if side x then b x else a x) := by
  intro f hf
  obtain ⟨u,v,bu,av,su,sv,ux,vy⟩ := reach f hf
  apply List.mem_map.mpr
  rcases split a b r X Y hx hy u v (bu.trans av.symm) with p|p
  · exact ⟨u,ux p,by simp [su,bu]⟩
  · exact ⟨v,vy p,by simp [sv,av]⟩

-- An individual tagged guard probe forces separation of equal-view inputs.
theorem askGuard {Q I : Type} (guard : Q → I → Bool)
    (q r : Q) (u v : I) (pos : guard q u = true) (neg : guard r v = false)
    (same : u = v) : q ≠ r := by
  intro eq
  rw [eq,same,neg] at pos
  contradiction

theorem askUpdate {Q I : Type} (update : Q → I → Q) (sensor : Q → Bool)
    (q r : Q) (u v : I)
    (pos : sensor (update q u) = true) (neg : sensor (update r v) = false)
    (same : u = v) : q ≠ r :=
  askGuard (fun x y => sensor (update x y)) q r u v pos neg same

-- A finite menu is recovered up to refinement at equal or lower cost.
-- A requirement is a set of history pairs that must be separated.
structure Menu (D M : Type) where
  separates : M → D → Prop
  price : M → Nat

def affords {D M : Type} (A : Menu D M) (R : D → Prop) (n : Nat) :=
  ∃ m, A.price m ≤ n ∧ ∀ d, R d → A.separates m d

theorem refinement {D M N : Type} (A : Menu D M) (B : Menu D N) :
    (∀ R n, affords A R n → affords B R n) ↔
    (∀ m, ∃ j, B.price j ≤ A.price m ∧ ∀ d, A.separates m d → B.separates j d) := by
  constructor
  · intro all m
    exact all _ _ ⟨m,Nat.le_refl _,fun _ h => h⟩
  · rintro refineMenu R n ⟨m,bound,covers⟩
    obtain ⟨j,cheap,enough⟩ := refineMenu m
    exact ⟨j,Nat.le_trans cheap bound,fun d hd => enough d (covers _ hd)⟩

-- After raising a price with weight 1/p to power p, exact integer
-- comparisons distinguish zero missing requirements.
theorem priceTest (b p miss fee cap : Nat) (pos : 0 < b)
    (small : b^p * 2^cap < (b+1)^p) :
    (b+miss)^p * 2^fee ≤ b^p * 2^cap ↔ miss = 0 ∧ fee ≤ cap := by
  constructor
  · intro h
    have hz : miss = 0 := by
      apply Classical.byContradiction
      intro hne
      have h1 : (b+1)^p ≤ (b+miss)^p := Nat.pow_le_pow_left (by omega) p
      have h2 := Nat.le_mul_of_pos_right ((b+miss)^p) (Nat.pow_pos (by decide : 0 < 2) (n:=fee))
      omega
    rw [hz,Nat.add_zero] at h
    have le := Nat.le_of_mul_le_mul_left h (Nat.pow_pos pos)
    exact ⟨hz,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le⟩
  · rintro ⟨rfl,h⟩
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)

#print axioms pair
#print axioms lower
#print axioms prefixBound
#print axioms split
#print axioms extraImage
#print axioms askGuard
#print axioms askUpdate
#print axioms refinement
#print axioms priceTest

end Testing
