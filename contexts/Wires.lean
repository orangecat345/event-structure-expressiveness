import Std
namespace WireCost
open Classical
variable {X Y Q S J K : Type}

/-- Each of the two readouts includes the predetermined input of the probe.
The late readout uses selector mask zero. The early readout is a function
of the left code and the right history because the chosen read is missing. -/
structure Grid (X Y Q S J K : Type) where
  edge : J → K → Prop
  x : X → J → Bool
  y : Y → K → Bool
  l : S → X → Q
  r : S → Y → Q
  f : Y → Q → Q
  g : X → Q → Q
  early : J → K → Bool → Y → Q → Bool
  late : J → K → Bool → Q → Bool
  diamond : ∀ s u v, f v (l s u) = g u (r s v)
  swap : ∀ j k, edge j k → ∀ s u v t, x u j = false →
    late j k t (f v (l s u)) = early j k t v (l s u)
  deny : ∀ j k, edge j k → ∀ s u v, x u j = true →
    early j k (y v k) v (l s u) = true
  allow : ∀ j k, edge j k → ∀ s u v t, y v k ≠ t →
    late j k t (g u (r s v)) = false

variable (G : Grid X Y Q S J K)

def determined {D I : Type} (z : S → D → Q) (bit : D → I → Bool) (q : Q) (i : I) : Prop :=
  ∀ s a r b, z s a = q → z r b = q → bit a i = bit b i

theorem both {D I : Type} (z : S → D → Q) (bit : D → I → Bool) (q : Q) (i : I)
    (h : ¬determined z bit q i) (t : Bool) : ∃ s a, z s a = q ∧ bit a i = t := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro s a r b ha hb
  have u : bit a i ≠ t := fun eq => bad ⟨s,a,ha,eq⟩
  have v : bit b i ≠ t := fun eq => bad ⟨r,b,hb,eq⟩
  cases t <;> cases h1 : bit a i <;> cases h2 : bit b i <;> simp_all

def covers (l : J → Prop) (r : K → Prop) : Prop :=
  ∀ j k, G.edge j k → l j ∨ r k

theorem forced (s : S) (u : X) (v : Y) :
    covers G (determined G.l G.x (G.l s u)) (determined G.r G.y (G.r s v)) := by
  intro j k miss
  by_cases left : determined G.l G.x (G.l s u) j
  · exact Or.inl left
  right
  apply Classical.byContradiction
  intro no
  obtain ⟨r,a,ea,za⟩ := both G.l G.x _ j left false
  obtain ⟨t,b,eb,ob⟩ := both G.l G.x _ j left true
  obtain ⟨w,c,ec,nc⟩ := both G.r G.y _ k no (!(G.y v k))
  have neq : G.y c k ≠ G.y v k := by simp [nc]
  have eq := G.swap j k miss r a v (G.y v k) za
  rw [ea,G.diamond,←ec,G.allow j k miss w u c _ neq,←eb,G.deny j k miss t b v ob] at eq
  contradiction

def mass {A : Type} (xs : List A) (w : A → Nat) := (xs.map w).sum

@[simp] theorem cons {A : Type} (x : A) (xs : List A) (w : A → Nat) :
    mass (x::xs) w = w x + mass xs w := by simp [mass]

theorem add {A : Type} (xs : List A) (f g : A → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [cons,ih]; omega

theorem scale {A : Type} (xs : List A) (k : Nat) (f : A → Nat) :
    mass xs (fun x => k * f x) = k * mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [cons,ih,Nat.mul_add]

theorem constant {A : Type} (xs : List A) (k : Nat) :
    mass xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem mono {A : Type} (xs : List A) (f g : A → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem exchange {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have z : mass ys (fun _ => 0) = 0 := by rw [constant,Nat.mul_zero]
    simpa [mass] using z.symm
  | cons x xs ih =>
    simp only [cons,ih]
    exact (add ys (f x) (fun y => mass xs (fun a => f a y))).symm

theorem light {A : Type} (xs : List A) (w : A → Nat) (k : Nat)
    (nonempty : 0 < xs.length) (h : mass xs w ≤ xs.length * k) :
    ∃ x, w x ≤ k := by
  apply Classical.byContradiction
  intro bad
  have hn : ∀ x ∈ xs, k+1 ≤ w x := by
    intro x _
    exact Nat.lt_of_not_ge fun le => bad ⟨x,le⟩
  have step := mono xs (fun _ => k+1) w hn
  rw [constant,Nat.mul_add,Nat.mul_one] at step
  omega

noncomputable def cell {A : Type} (z : S → A → Q) (w : Q → Nat) (a : A) (q : Q) :=
  if ∃ s, z s a = q then w q else 0

theorem lightRow {A : Type} (as : List A) (qs : List Q) (z : S → A → Q) (w : Q → Nat)
    (k : Nat) (nonempty : 0 < as.length)
    (capacity : ∀ q ∈ qs, k * mass as (fun a => cell z w a q) ≤ as.length) :
    ∃ a, k * mass qs (cell z w a) ≤ qs.length := by
  apply light as (fun a => k * mass qs (cell z w a)) qs.length nonempty
  rw [scale,exchange as qs (cell z w),←scale]
  have b := mono qs _ (fun _ => as.length) capacity
  rw [constant,Nat.mul_comm] at b
  exact b

theorem oneHit (qs : List Q) (q : Q) (w : Q → Nat) (mem : q ∈ qs) :
    w q ≤ mass qs (fun a => if q=a then w a else 0) := by
  induction qs with
  | nil => simp at mem
  | cons a rest ih =>
    rw [cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem atMost (qs : List Q) (q : Q) (w : Q → Nat) (nd : qs.Nodup) :
    mass qs (fun a => if a=q then w q else 0) ≤ if q ∈ qs then w q else 0 := by
  induction qs with
  | nil => simp [mass]
  | cons a rest ih =>
    obtain ⟨fresh,nod⟩ := List.nodup_cons.mp nd
    specialize ih nod
    by_cases eq : a=q
    · subst a
      simp [fresh] at ih
      rw [cons,ih]
      simp
    · rw [cons]
      simp [eq,Ne.symm eq,ih]

theorem debit {A : Type} (qs : List Q) (z : S → A → Q) (w : Q → Nat)
    (a : A) (survive : List S)
    (univ : ∀ s, z s a ∈ qs) (nd : (survive.map fun s => z s a).Nodup) :
    mass survive (fun s => w (z s a)) ≤ mass qs (cell z w a) := by
  let pay := fun (s : S) (q : Q) => if z s a=q then w q else 0
  have h := mono survive (fun s => w (z s a)) (fun s => mass qs (pay s))
    (fun s _ => oneHit qs (z s a) w (univ s))
  rw [exchange survive qs pay] at h
  apply Nat.le_trans h
  apply mono
  intro q _
  have m := atMost _ q w nd
  have eq : mass (survive.map fun s => z s a) (fun v => if v=q then w q else 0) =
      mass survive (fun s => pay s q) := by simp [mass,pay,Function.comp_def]
  rw [eq] at m
  apply Nat.le_trans m
  unfold cell
  split
  · next mem =>
      obtain ⟨s,_,hs⟩ := List.mem_map.mp mem
      simp [show ∃ s, z s a = q from ⟨s,hs⟩]
  · exact Nat.zero_le _

theorem backwards (xs : List S) (z : S → Q) (f : Q → Q)
    (nd : (xs.map fun s => f (z s)).Nodup) : (xs.map z).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at *
  exact nd.imp fun h e => h (congrArg f e)

/-- The equal-size Boolean cube can be given abstractly by a list invariant
under the flip of any single bit. Markers and data may be different indices. -/
structure Cube (X I : Type) where
  rows : List X
  bit : X → I → Bool
  flip : I → X → X
  change : ∀ i x, bit (flip i x) i = !(bit x i)
  fixed : ∀ i j, i ≠ j → ∀ x, bit (flip i x) j = bit x j
  uniform : ∀ i f, mass rows (fun x => f (flip i x)) = mass rows f

theorem thin {I : Type} (C : Cube X I) (fields : List I) (nd : fields.Nodup)
    (f : X → Nat) (cap : ∀ x, f x ≤ 1)
    (fix : ∀ i ∈ fields, ∀ a b, f a ≠ 0 → f b ≠ 0 → C.bit a i = C.bit b i) :
    2^fields.length * mass C.rows f ≤ C.rows.length := by
  induction fields generalizing f with
  | nil =>
    have h := mono C.rows f (fun _ => 1) fun x _ => cap x
    simpa [constant] using h
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let f' := fun x => f x + f (C.flip i x)
    have bound (x) : f' x ≤ 1 := by
      have cx := cap x
      have cf := cap (C.flip i x)
      unfold f'
      by_cases z : f x = 0
      · omega
      by_cases w : f (C.flip i x) = 0
      · omega
      have t := fix i (by simp) x _ z w
      rw [C.change] at t
      cases v : C.bit x i <;> simp_all
    have sel (j) (hj : j ∈ is) (x) (h : f' x ≠ 0) : ∃ a, f a ≠ 0 ∧ C.bit a j = C.bit x j := by
      by_cases z : f x = 0
      · have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
        exact ⟨C.flip i x,by simpa [f',z] using h,C.fixed i j ne x⟩
      · exact ⟨x,z,rfl⟩
    have step := ih tail f' bound (by
      intro j hj x y hx hy
      obtain ⟨a,ha,ea⟩ := sel j hj x hx
      obtain ⟨b,hb,eb⟩ := sel j hj y hy
      rw [←ea,←eb]
      exact fix j (by simp [hj]) a b ha hb)
    unfold f' at step
    rw [add,C.uniform,←Nat.two_mul,←Nat.mul_assoc] at step
    simpa only [List.length_cons,Nat.pow_succ] using step

theorem capacity {I : Type} (C : Cube X I) (z : S → X → Q) (q : Q) (w : Q → Nat)
    (k : Nat) (fields : List I) (nd : fields.Nodup) (size : k * w q = 2^fields.length)
    (fix : ∀ i ∈ fields, determined z C.bit q i) :
    k * mass C.rows (fun a => cell z w a q) ≤ C.rows.length := by
  let f : X → Nat := fun a => if ∃ s, z s a = q then 1 else 0
  have bound : ∀ a, f a ≤ 1 := by intro a; unfold f; split <;> omega
  have h := thin C fields nd f bound (by
    intro i hi a b ha hb
    simp [f] at ha hb
    obtain ⟨s,hs⟩ := ha
    obtain ⟨r,hr⟩ := hb
    exact fix i hi s a r b hs hr)
  have eq : (fun a => cell z w a q) = fun a => w q * f a := by
    funext a
    unfold cell f
    split <;> simp
  rw [eq,scale,←Nat.mul_assoc,size]
  exact h

/-- A product-table theorem. The two column-capacity hypotheses say that
a code fixing r signal bits and the local marker occurs in at most
one in k * 2^r rows. No cardinality bound on the type S of starts. -/
theorem extract (xs : List X) (ys : List Y) (qs : List Q)
    (costL : (J → Prop) → Nat) (costR : (K → Prop) → Nat)
    (k h : Nat) (px : 0 < xs.length) (py : 0 < ys.length)
    (cl : ∀ q ∈ qs, k * mass xs (fun a => cell G.l
      (fun v => costL (determined G.l G.x v)) a q) ≤ xs.length)
    (cr : ∀ q ∈ qs, k * mass ys (fun b => cell G.r
      (fun v => costR (determined G.r G.y v)) b q) ≤ ys.length)
    (ul : ∀ s u, G.l s u ∈ qs) (ur : ∀ s v, G.r s v ∈ qs)
    (keep : ∀ u v, ∃ ss : List S, ss.length = h ∧
       (ss.map fun s => G.f v (G.l s u)).Nodup) :
    ∃ (ss : List S) (A : S → J → Prop) (B : S → K → Prop),
      ss.length = h ∧ (∀ s, covers G (A s) (B s)) ∧
      k * mass ss (fun s => costL (A s)) ≤ qs.length ∧
      k * mass ss (fun s => costR (B s)) ≤ qs.length := by
  let w := fun q => costL (determined G.l G.x q)
  let t := fun q => costR (determined G.r G.y q)
  obtain ⟨u,bu⟩ := lightRow xs qs G.l w k px cl
  obtain ⟨v,bv⟩ := lightRow ys qs G.r t k py cr
  obtain ⟨ss,sz,nd⟩ := keep u v
  have nd' : (ss.map fun s => G.g u (G.r s v)).Nodup := by
    simp only [G.diamond] at nd
    exact nd
  have nl := backwards ss (fun s => G.l s u) (G.f v) nd
  have nr := backwards ss (fun s => G.r s v) (G.g u) nd'
  have dl := debit qs G.l w u ss (fun s => ul s u) nl
  have dr := debit qs G.r t v ss (fun s => ur s v) nr
  exact ⟨ss,(fun s => determined G.l G.x (G.l s u)),
    (fun s => determined G.r G.y (G.r s v)),sz,(fun s => forced G s u v),
    Nat.le_trans (Nat.mul_le_mul_left k dl) bu,
    Nat.le_trans (Nat.mul_le_mul_left k dr) bv⟩


/-- Markers are the left summand. A data coordinate belongs to the right
summand. For an unused code all these universal predicates are harmless. -/
structure Axis (X S Q I M : Type) (z : S → X → Q) (data : X → I → Bool) (k : Nat) where
  C : Cube X (M ⊕ I)
  nonempty : 0 < C.rows.length
  markers : List M
  dims : List I
  nm : markers.Nodup
  ni : dims.Nodup
  size : k = 2^markers.length
  sep : ∀ m ∈ markers, ∀ q, determined z C.bit q (.inl m)
  agree : ∀ a i, C.bit a (.inr i) = data a i

variable {M : Type}

noncomputable def charge {I : Type} (dims : List I) (d : I → Prop) : Nat :=
  2^(dims.filter fun i => decide (d i)).length

theorem unitCap {I : Type} {z : S → X → Q} {data : X → I → Bool} {k : Nat}
    (A : Axis X S Q I M z data k) (q : Q) :
    k * mass A.C.rows (fun a => cell z
      (fun v => charge A.dims (determined z data v)) a q) ≤ A.C.rows.length := by
  let ds := A.dims.filter fun i => decide (determined z data q i)
  let fields : List (M ⊕ I) := A.markers.map Sum.inl ++ ds.map Sum.inr
  have dn : ds.Nodup := List.Pairwise.filter _ A.ni
  have nd : fields.Nodup := by
    unfold fields
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact A.nm.imp fun ne e => ne (Sum.inl.inj e)
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact dn.imp fun ne e => ne (Sum.inr.inj e)
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      simp
  apply capacity A.C z q _ k fields nd
  · simp only [fields,List.length_append,List.length_map,Nat.pow_add,charge,ds,A.size]
  intro i hi
  rcases List.mem_append.mp hi with left|right
  · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp left
    exact A.sep m hm q
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp right
    have hd := of_decide_eq_true (List.mem_filter.mp hj).2
    intro s a r b ha hb
    rw [A.agree,A.agree]
    exact hd s a r b ha hb

theorem retained {N : Type} (k h : Nat)
    (L : Axis X S Q J M G.l G.x k) (R : Axis Y S Q K N G.r G.y k)
    (qs : List Q) (ul : ∀ s u, G.l s u ∈ qs) (ur : ∀ s v, G.r s v ∈ qs)
    (keep : ∀ u v, ∃ ss : List S, ss.length = h ∧
       (ss.map fun s => G.f v (G.l s u)).Nodup) :
    ∃ (ss : List S) (A : S → J → Prop) (B : S → K → Prop),
      ss.length = h ∧ (∀ s, covers G (A s) (B s)) ∧
      k * mass ss (fun s => charge L.dims (A s)) ≤ qs.length ∧
      k * mass ss (fun s => charge R.dims (B s)) ≤ qs.length :=
  extract G L.C.rows R.C.rows qs (charge L.dims) (charge R.dims)
    k h L.nonempty R.nonempty (fun q _ => unitCap L q) (fun q _ => unitCap R q) ul ur keep

#print axioms forced
#print axioms thin
#print axioms unitCap
#print axioms extract
#print axioms retained
end WireCost
