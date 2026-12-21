import Std

-- Adapt the local case split from concurrency/Profile.lean.
-- Each certificate must name the actual charged slots at x,z,t.
namespace SliceLoss
variable {K : Type} [DecidableEq K]

-- false indexes the P column, true the Q column.
def val (D : List K) (a b : K → K) (s : K × Bool) : K :=
  if s.2 then (if b s.1 ∈ D then b (a s.1) else b s.1) else a s.1

def Twice (D U : List K) (a b : K → K) (x f : K) : Prop :=
  ∃ i j : K × Bool, i.1 ∈ U ∧ j.1 ∈ U ∧ i ≠ j ∧
    val D a b i = f ∧ val D a b j = f ∧
    i.1 ∈ [x,b x,a x] ∧ j.1 ∈ [x,b x,a x]

-- sep is the symmetric backward closure of the guard conflicts.
def Strong (E D : List K) (sep : K → K → Prop) (x : K) : Prop :=
  (∀ e ∈ E, sep x e) ∧ (∀ d ∈ D, sep x d)

-- A Q slot is reserved for one target only if b u lies in D or a(D).
def Full (D : List K) (a b : K → K) (i : K × Bool) : Prop :=
  i.2 = false ∨ b i.1 ∈ D ∨ ∃ d ∈ D, b i.1 = a d

def Extra (E D U : List K) (a b : K → K) (sep : K → K → Prop) (x : K) : Prop :=
  x ∈ U ∧ Strong E D sep x ∧ b x ∈ U ∧ ¬ Full D a b (x,true)

def Single (E D U : List K) (a b : K → K) (sep : K → K → Prop) (x f : K) : Prop :=
  ∃ i : K × Bool, i.1 ∈ U ∧ Strong E D sep i.1 ∧
    val D a b i = f ∧ i.1 ∈ [x,b x,a x] ∧ Full D a b i

theorem alternative (E D U : List K) (a b : K → K) (sep : K → K → Prop)
    (symm : ∀ i j, sep i j → sep j i)
    (irr : ∀ i, ¬ sep i i)
    (hd : ∀ i ∈ D, ∀ d ∈ D, sep (a i) d)
    (hb : ∀ i ∈ D, ∀ e ∈ E, sep (a i) (b e))
    (x : K)
    (backA : ∀ v, v = x ∨ v = b x → ∀ d ∈ D, sep (a v) (a d) → sep v d)
    (backB : ∀ e ∈ E, sep (b (a x)) (b e) → sep (a x) e)
    (xc : ∀ e ∈ E, sep x e)
    (zc : ∀ e ∈ E, sep (b x) e)
    (hx : x ∈ D ∨ x ∈ U) (hz : b x ∈ D ∨ b x ∈ U)
    (ht : a x ∈ E ∨ a x ∈ D ∨ a x ∈ U)
    (comm : a (b x) = b (a x)) :
    Single E D U a b sep x (a (b x)) ∨ Twice D U a b x (a (b x)) ∨
      Extra E D U a b sep x := by
  have fromZ (h : Strong E D sep (b x)) : Single E D U a b sep x (a (b x)) := by
    have zu : b x ∈ U := hz.resolve_left (fun zd => irr _ (h.2 _ zd))
    exact ⟨(b x,false),zu,h,rfl,by simp,.inl rfl⟩
  have xStrong (td : a x ∈ D) : Strong E D sep x :=
    ⟨xc, fun d dh => backA x (.inl rfl) d dh (symm _ _ (hd d dh _ td))⟩
  have zStrong (te : a x ∈ E) : Strong E D sep (b x) := by
    refine ⟨zc, fun d dh => backA _ (.inr rfl) d dh ?_⟩
    rw [comm]
    exact symm _ _ (hb d dh _ te)
  rcases ht with te|td|tu
  · exact .inl (fromZ (zStrong te))
  · have xs := xStrong td
    have xu := hx.resolve_left (fun xd => irr _ (xs.2 _ xd))
    by_cases zd : b x ∈ D
    · exact .inl ⟨(x,true),xu,xs,by simp [val,zd,comm],by simp,.inr (.inl zd)⟩
    · have zu := hz.resolve_left zd
      by_cases h : ∃ d ∈ D, b x = a d
      · obtain ⟨d,hd',eq⟩ := h
        exact .inl (fromZ ⟨zc,by rw [eq]; exact hd _ hd'⟩)
      · exact .inr (.inr ⟨xu,xs,zu,by simp [Full,zd,h]⟩)
  · rcases hz with zd|zu
    · have fn : b (a x) ∉ D := by
        rw [← comm]
        exact fun h => irr _ (hd _ zd _ h)
      rcases hx with xd|xu
      · have ts : Strong E D sep (a x) := by
          refine ⟨fun e eh => backB e eh ?_,hd _ xd⟩
          rw [← comm]
          exact hb _ zd e eh
        exact .inl ⟨(a x,true),tu,ts,by simp [val,fn,comm],by simp,
          .inr (.inr ⟨b x,zd,comm.symm⟩)⟩
      · have ne : ((x,true) : K × Bool) ≠ (a x,true) := by
          intro h
          have eq : x = a x := congrArg Prod.fst h
          exact fn (eq ▸ zd : b (a x) ∈ D)
        right; left; exact ⟨(x,true),(a x,true),xu,tu,ne,by simp [val,zd,comm],
          by simp [val,fn,comm],by simp,by simp⟩
    · by_cases fd : a (b x) ∈ D
      · exact .inl (fromZ ⟨zc,fun d dh => backA _ (.inr rfl) d dh
          (symm _ _ (hd d dh _ fd))⟩)
      · have fn : b (a x) ∉ D := by rw [← comm]; exact fd
        right; left; exact ⟨(b x,false),(a x,true),zu,tu,by simp,rfl,
          by simp [val,fn,comm],by simp,by simp⟩

theorem constants : 19897^6 + 11166^6 ≤ (20000:Nat)^6 ∧
    32 * 11166^6 ≤ (19897:Nat)^6 ∧
    2*19897 + 11166 = (50960:Nat) ∧
    2*19897 + 11166*92/100 > (50000:Nat) := by decide

#print axioms alternative
#print axioms constants
end SliceLoss
