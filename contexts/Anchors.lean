import Std
namespace PositiveRows
open Classical
variable {X Y J K Q S : Type}

/-- The two zero rows are the empty signal strings with opposite markers.
Other rows consist of both marker values for every nonempty signal string. -/
structure Side (S X J Q : Type) where
  code : S → X → Q
  bit : X → J → Bool
  mark : X → Bool
  read : ∀ s t u v, code s u = code t v → mark u = mark v
  inj : ∀ u v, mark u = mark v → (∀ i, bit u i = bit v i) → u=v
  root : Bool → X
  rest : List X
  nd : (root false :: root true :: rest).Nodup
  zero : ∀ b i, bit (root b) i = false

def owns (L : Side S X J Q) (u : X) (q : Q) : Prop :=
  (∃ s, L.code s u = q) ∧
  ∀ t a, L.code t a = q → ∀ j, L.bit u j = true → L.bit a j = true

theorem unique (L : Side S X J Q) (u v : X) (q : Q)
    (hu : owns L u q) (hv : owns L v q) : u=v := by
  obtain ⟨⟨s,hs⟩,fu⟩ := hu
  obtain ⟨⟨t,ht⟩,fv⟩ := hv
  apply L.inj _ _ (L.read s t _ _ (hs.trans ht.symm))
  intro j
  specialize fu t v ht j
  specialize fv s u hs j
  cases a : L.bit u j <;> cases b : L.bit v j <;> simp_all

/-- The probe includes the common suffix that fills in the remaining
left positions if required. The early and late paths coincide when
the triggering left bit is absent. -/
structure Grid (S X Y J K Q : Type) where
  L : Side S X J Q
  R : Side S Y K Q
  f : Y → Q → Q
  g : X → Q → Q
  late : J → K → Q → Q
  early : J → K → Y → Q → Q
  test : X → J → K → Q → Bool
  diamond : ∀ s u v, f v (L.code s u) = g u (R.code s v)
  swap : ∀ s u v j k, L.bit u j = false →
    late j k (f v (L.code s u)) = early j k v (L.code s u)
  deny : ∀ s u v j k, L.bit u j = true → R.bit v k = true →
    test u j k (early j k v (L.code s u)) = false
  allow : ∀ t u v j k, L.bit u j = true → R.bit v k = false →
    test u j k (late j k (g u (R.code t v))) = true

variable (G : Grid S X Y J K Q)

theorem positive (s : S) (u : X) (v : Y) :
    owns G.L u (G.L.code s u) ∨ owns G.R v (G.R.code s v) := by
  by_cases good : owns G.L u (G.L.code s u)
  · exact Or.inl good
  right
  refine ⟨⟨s,rfl⟩,?_⟩
  intro t b hb k k1
  cases hk : G.R.bit b k with
  | true => rfl
  | false =>
    exfalso
    apply good
    refine ⟨⟨s,rfl⟩,?_⟩
    intro r a ha j j1
    cases hj : G.L.bit a j with
    | true => rfl
    | false =>
      have eq := G.deny s u v j k j1 k1
      rw [←ha,←G.swap r a v j k hj,ha,G.diamond,←hb,G.allow t u b j k j1 hk] at eq
      contradiction

noncomputable def owners (L : Side S X J Q) (qs : List Q) (u : X) : List Q :=
  qs.filter fun q => decide (owns L u q)

@[simp] theorem listed (L : Side S X J Q) (qs : List Q) (u : X) (q : Q) :
    q ∈ owners L qs u ↔ q ∈ qs ∧ owns L u q := by simp [owners]

def outputs (G : Grid S X Y J K Q) (u : X) (v : Y) (h : Nat) :=
  ∃ zs : List Q, zs.Nodup ∧ zs.length = h ∧ ∀ q ∈ zs, ∃ s, G.f v (G.L.code s u)=q

theorem joint (qs : List Q) (u : X) (v : Y) (h : Nat)
    (left : ∀ s x, G.L.code s x ∈ qs) (right : ∀ s y, G.R.code s y ∈ qs)
    (survive : outputs G u v h) :
    h ≤ (owners G.L qs u).length + (owners G.R qs v).length := by
  obtain ⟨zs,nd,len,hits⟩ := survive
  have sub : zs ⊆ (owners G.L qs u).map (G.f v) ++ (owners G.R qs v).map (G.g u) := by
    intro q mem
    obtain ⟨s,rfl⟩ := hits q mem
    apply List.mem_append.mpr
    rcases positive G s u v with a|b
    · exact Or.inl (List.mem_map.mpr ⟨_,(listed _ _ _ _).mpr ⟨left s u,a⟩,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,(listed _ _ _ _).mpr ⟨right s v,b⟩,(G.diamond s u v).symm⟩)
  simpa [len] using nd.length_le_of_subset sub


theorem anchor (L : Side S X J Q) (qs : List Q) (b : Bool) (h : Nat)
    (out : ∀ s x, L.code s x ∈ qs) (f : Q → Q)
    (ret : ∃ zs : List Q, zs.Nodup ∧ zs.length=h ∧
       ∀ q ∈ zs, ∃ s, f (L.code s (L.root b))=q) :
    h ≤ (owners L qs (L.root b)).length := by
  obtain ⟨zs,nd,len,hits⟩ := ret
  have sub : zs ⊆ (owners L qs (L.root b)).map f := by
    intro q mem
    obtain ⟨s,rfl⟩ := hits q mem
    apply List.mem_map.mpr
    refine ⟨_, (listed _ _ _ _).mpr ⟨out s _,⟨s,rfl⟩,?_⟩,rfl⟩
    intro t a _ j hj
    simp [L.zero] at hj
  simpa [len] using nd.length_le_of_subset sub

theorem debit (L : Side S X J Q) (qs : List Q) (h d : Nat) (nod : qs.Nodup)
    (base : ∀ b, h ≤ (owners L qs (L.root b)).length)
    (extra : ∀ x, d ≤ (owners L qs x).length) :
    2*h+L.rest.length*d ≤ qs.length := by
  let rows := L.root false :: L.root true :: L.rest
  let f := owners L qs
  have nd : (rows.flatMap f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => List.Nodup.sublist List.filter_sublist nod,?_⟩
    apply L.nd.imp
    intro a b ne p hp q hq eq
    rw [←eq] at hq
    exact ne (unique L _ _ _ ((listed _ _ _ _).mp hp).2 ((listed _ _ _ _).mp hq).2)
  have sub : rows.flatMap f ⊆ qs := by
    intro q hq
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hq
    exact ((listed _ _ _ _).mp hx).1
  have count (xs : List X) : xs.length*d ≤ (xs.flatMap f).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatMap_cons,List.length_append]
      have h1 : d ≤ (f x).length := extra x
      omega
  have k := nd.length_le_of_subset sub
  have a : h ≤ (f (L.root false)).length := base false
  have b : h ≤ (f (L.root true)).length := base true
  have c := count L.rest
  simp only [rows,List.flatMap_cons,List.length_append] at k
  omega

theorem minimum (f : X → Nat) (x : X) : ∃ u, ∀ v, f u ≤ f v := by
  suffices ∀ n, ∀ w, f w = n → ∃ u, ∀ v, f u ≤ f v from this (f x) x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w eq
    by_cases best : ∀ v, f w ≤ f v
    · exact ⟨w,best⟩
    have bad : ∃ v, f v < n := by
      apply Classical.byContradiction
      intro no
      exact best (fun v => eq ▸ Nat.le_of_not_gt (fun lt => no ⟨v,lt⟩))
    obtain ⟨v,lt⟩ := bad
    exact ih _ lt v rfl

/-- Both loads are certified by one split of h. The actual start set S may
be larger, with a different choice of surviving representatives at every pair. -/
theorem retained (qs : List Q) (h : Nat) (nd : qs.Nodup)
    (left : ∀ s x, G.L.code s x ∈ qs) (right : ∀ s y, G.R.code s y ∈ qs)
    (survive : ∀ u v, outputs G u v h) :
    ∃ r : Nat, r ≤ h ∧
      2*h+G.L.rest.length*(h-r) ≤ qs.length ∧
      2*h+G.R.rest.length*r ≤ qs.length := by
  have first (b : Bool) : h ≤ (owners G.L qs (G.L.root b)).length := by
    exact anchor G.L qs b h left (G.f (G.R.root false)) (survive _ _)
  have second (b : Bool) : h ≤ (owners G.R qs (G.R.root b)).length := by
    apply anchor G.R qs b h right (G.g (G.L.root false))
    obtain ⟨zs,nz,len,hits⟩ := survive (G.L.root false) (G.R.root b)
    refine ⟨zs,nz,len,?_⟩
    intro q hq
    obtain ⟨s,rfl⟩ := hits q hq
    exact ⟨s,(G.diamond s _ _).symm⟩
  obtain ⟨u,hu⟩ := minimum (fun x => (owners G.L qs x).length) (G.L.root false)
  obtain ⟨v,hv⟩ := minimum (fun y => (owners G.R qs y).length) (G.R.root false)
  have count := joint G qs u v h left right (survive u v)
  let r := min h (owners G.R qs v).length
  refine ⟨r,Nat.min_le_left _ _,debit G.L qs h (h-r) nd first ?_,debit G.R qs h r nd second ?_⟩
  · intro x
    exact Nat.le_trans (show h-r ≤ (owners G.L qs u).length by unfold r; omega) (hu x)
  · intro y
    exact Nat.le_trans (Nat.min_le_right _ _) (hv y)

theorem balanced (h r m K : Nat) (le : r ≤ h)
    (a : 2*h+2*m*(h-r) ≤ K) (b : 2*h+2*m*r ≤ K) :
    (m+2)*h ≤ K := by
  have eq : 2*m*(h-r)+2*m*r = 2*(m*h) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel le,Nat.mul_assoc]
  rw [Nat.add_mul]
  omega

#print axioms positive
#print axioms retained
#print axioms balanced
end PositiveRows
