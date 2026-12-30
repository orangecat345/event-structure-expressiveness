import Private
namespace WM
abbrev Word (n : Nat) := Fin n → Bool

theorem mapND {X Y : Type} {f : X → Y} {l : List X}
    (h : Function.Injective f) (nd : l.Nodup) : (l.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (h eq)) nd

def consBit {n : Nat} (b : Bool) (x : Word n) : Word (n+1) :=
  Fin.cases (motive:=fun _ => Bool) b x

theorem consInj {n : Nat} {b : Bool} : Function.Injective (@consBit n b) := by
  intro x y h
  exact funext (fun j => by simpa [consBit] using congrFun h j.succ)

def words : (n : Nat) → List (Word n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => ((words n).map (consBit false)) ++ ((words n).map (consBit true))

theorem wordsLen (n : Nat) : (words n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem wordsND (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨mapND consInj ih,mapND consInj ih,?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    intro he
    have eq := congrFun he 0
    simp [consBit] at eq

theorem wordsAll {n : Nat} (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    simp only [words,List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    let t : Word n := fun i => x i.succ
    have h : consBit (x 0) t=x := by
      funext j
      cases j using Fin.cases <;> simp [consBit,t]
    rw [words,List.mem_append]
    cases y : x 0 with
    | false => exact Or.inl (List.mem_map.mpr ⟨t,ih t,by rw [←y,h]⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨t,ih t,by rw [←y,h]⟩)

theorem noSpare {n : Nat} (f : Word n → Word n) (x : Word n)
    (inj : Function.Injective f) (apart : ∀ y, f y ≠ x) : False := by
  have nd : (x :: (words n).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,mapND inj (wordsND n)⟩
    intro h
    obtain ⟨y,_,eq⟩ := List.mem_map.mp h
    exact apart y eq
  have sub : x :: (words n).map f ⊆ words n := fun _ _ => wordsAll _
  have hh := nd.length_le_of_subset sub
  simp at hh
  omega

/-- Delete the chosen bit by moving bit zero into its slot. -/
def omitBit {n : Nat} (p : Fin (n+1)) (x : Word (n+1)) : Word n :=
  fun i => if i.succ=p then x 0 else x i.succ

theorem restore {n : Nat} {x y : Word (n+1)} {p : Fin (n+1)}
    (hp : x p=y p) (eq : omitBit p x=omitBit p y) : x=y := by
  funext j
  cases j using Fin.cases with
  | zero =>
    cases p using Fin.cases with
    | zero => exact hp
    | succ i => simpa [omitBit] using congrFun eq i
  | succ i =>
    by_cases h : i.succ=p
    · rw [h]; exact hp
    · simpa [omitBit,h] using congrFun eq i

namespace Machine
variable {n : Nat} {e : Fin n → Bool}

theorem noSmall (m : Machine e (Word n)) : False := by
  have h := m.anyFree (List.finRange n) List.mem_finRange
  let f := fun s => (h s).choose
  have live : ∀ s, m.live (free s) (f s) := fun s => (h s).choose_spec
  have w := m.move (a:=.post) (live (fun _ => true)) (by simp [Enabled,free])
  refine noSpare f (m.update (f (fun _ => true)) .post) ?_ ?_
  · intro s t eq
    exact congrArg State.got (m.unique (live s) (by rw [eq];exact live t))
  · intro s eq
    have k := live s
    rw [eq] at k
    have he := congrArg State.busy (m.unique k w)
    contradiction

theorem noPrivate (m : Machine e (Word (n+1))) (p : Fin (n+1)) (a : Act (Fin n))
    (keep : ∀ s x b, m.live s x → Enabled e s b → b ≠ a → m.update x b p = x p) :
    False := by
  obtain ⟨v,h,y,k,vy⟩ := m.fixedSlice (List.finRange n) List.mem_finRange (fun x => x p) a keep
  let f := fun s => (h s).choose
  have live : ∀ s, m.live (free s) (f s) ∧ f s p=v := fun s => (h s).choose_spec
  refine noSpare (fun s => omitBit p (f s)) (omitBit p y) ?_ ?_
  · intro s t eq
    have ex := restore ((live s).2.trans (live t).2.symm) eq
    exact congrArg State.got (m.unique (live s).1 (by rw [ex]; exact (live t).1))
  · intro s eq
    have ex := restore ((live s).2.trans vy.symm) eq
    have hx := (live s).1
    rw [ex] at hx
    have he := congrArg State.busy (m.unique hx k)
    contradiction

/-- Any injection of k free early flags into admissible occupied masks gives
    2^n + 2^k pairwise different reachable codes, even with multiple encodings. -/
theorem count {Q : Type} (m : Machine e Q) {k : Nat}
    (extend : Word k → Word n) (inj : Function.Injective extend)
    (supported : ∀ x i, extend x i=true → e i=true)
    (xs : List Q) (cover : ∀ s x, m.live s x → x ∈ xs) :
    2^n+2^k ≤ xs.length := by
  have f0 := m.anyFree (List.finRange n) List.mem_finRange
  have g0 := fun x => m.anyWait (List.finRange n) List.mem_finRange (extend x) (supported x)
  let f := fun s => (f0 s).choose
  let g := fun s => (g0 s).choose
  have hf : ∀ s, m.live (free s) (f s) := fun s => (f0 s).choose_spec
  have hg : ∀ s, m.live ⟨extend s,true⟩ (g s) := fun s => (g0 s).choose_spec
  have nd : ((words n).map f ++ (words k).map g).Nodup := by
    refine List.nodup_append.mpr ⟨mapND ?_ (wordsND n),mapND ?_ (wordsND k),?_⟩
    · intro s t eq
      exact congrArg State.got (m.unique (hf s) (by rw [eq];exact hf t))
    · intro s t eq
      exact inj (congrArg State.got (m.unique (hg s) (by rw [eq]; exact hg t)))
    · intro a ha b hb
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      intro eq
      have hs := hf s
      rw [eq] at hs
      have bad := congrArg State.busy (m.unique hs (hg t))
      contradiction
  have sub : (words n).map f ++ (words k).map g ⊆ xs := by
    intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
      exact cover _ _ (hf s)
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
      exact cover _ _ (hg s)
  simpa [wordsLen] using nd.length_le_of_subset sub
end Machine
end WM
#print axioms WM.Machine.noSmall
#print axioms WM.Machine.noPrivate
#print axioms WM.Machine.count

