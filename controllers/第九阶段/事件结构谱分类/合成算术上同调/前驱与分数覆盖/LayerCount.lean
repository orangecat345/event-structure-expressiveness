import Std
namespace Spectrum.History.Counter
namespace LayerPrice

variable {V L C B : Type}

def bill (U : List V) (s : V → List L) (g : V → L → C) :=
  U.flatMap fun i => (s i).map (g i)
def price (U : List V) (b : V → Nat) := (U.map b).sum

theorem billMember {i : V} {l : L} {U : List V} {s : V → List L} {g : V → L → C}
    (a : i ∈ U) (d : l ∈ s i) : g i l ∈ bill U s g :=
  List.mem_flatMap.mpr ⟨i,a,List.mem_map.mpr ⟨l,d,rfl⟩⟩

theorem billSize (U : List V) (s : V → List L) (g : V → L → C) :
    (bill U s g).length = price U (fun i => (s i).length) := by
  induction U with
  | nil => simp [bill,price]
  | cons i U ih =>
    simp only [bill,List.flatMap_cons,List.length_append,List.length_map,
      price,List.map_cons,List.sum_cons] at *
    rw [ih]

theorem mapped {g : V → C} (U : List V) (h : U.Nodup)
    (p : ∀ i ∈ U, ∀ j ∈ U, g i = g j → i = j) : (U.map g).Nodup := by
  induction U with
  | nil => simp
  | cons i U ih =>
    obtain ⟨a,t⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro q
      obtain ⟨j,u,r⟩ := List.mem_map.mp q
      exact a (p j (.tail i u) i (.head _) r ▸ u)
    · exact ih t (fun k e j v => p k (.tail _ e) j (.tail _ v))

theorem distinctBill {U : List V} {s : V → List L} {g : V → L → C}
    (a : U.Nodup) (b : ∀ i, (s i).Nodup)
    (d : ∀ i l, l ∈ s i → ∀ j m, m ∈ s j → g i l = g j m → i = j ∧ l = m) : (bill U s g).Nodup := by
  induction U with
  | nil => simp [bill]
  | cons i U ih =>
    obtain ⟨q,z⟩ := List.nodup_cons.mp a
    rw [bill,List.flatMap_cons,List.nodup_append]
    refine ⟨mapped _ (b i) (fun l e m f h => (d i l e i m f h).2),ih z,?_⟩
    intro x u y v e
    obtain ⟨l,y0,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,t,u⟩ := List.mem_flatMap.mp v
    obtain ⟨m,y1,rfl⟩ := List.mem_map.mp u
    exact q ((d i l y0 j m y1 e).1.symm ▸ t)

theorem debit {A S T R : List C} (a : A.Nodup) (b : S.Nodup) (c : T.Nodup)
    (p : ∀ i ∈ A, i ∉ S) (q : ∀ i ∈ A, i ∉ T) (e : ∀ i ∈ S, i ∉ T)
    (sub : ∀ i, i ∈ A ∨ i ∈ S ∨ i ∈ T → i ∈ R) :
    A.length + S.length + T.length ≤ R.length := by
  have u : (A ++ S).Nodup := List.nodup_append.mpr ⟨a,b,by
    rintro x f _ g rfl
    exact p x f g⟩
  have v : (A ++ S ++ T).Nodup := List.nodup_append.mpr ⟨u,c,by
    rintro x f _ g rfl
    rcases List.mem_append.mp f with f|f
    · exact q x f g
    · exact e x f g⟩
  have r : A ++ S ++ T ⊆ R := by
    intro x f
    exact sub x (by simpa [or_assoc] using f)
  simpa [Nat.add_assoc] using v.length_le_of_subset r

theorem lower {m R : List C} {U F : List V} {s : V → List L}
    {g : V → L → C} {p : V → C} (a : m.Nodup) (b : U.Nodup) (c : F.Nodup)
    (t : ∀ i, (s i).Nodup)
    (uniq : ∀ i l, l ∈ s i → ∀ j r, r ∈ s j → g i l = g j r → i = j ∧ l = r)
    (each : ∀ i ∈ F, ∀ j ∈ F, p i = p j → i = j)
    (mainSlot : ∀ i l, l ∈ s i → g i l ∉ m)
    (mainPay : ∀ i ∈ F, p i ∉ m)
    (sep : ∀ i l, l ∈ s i → ∀ j ∈ F, g i l ≠ p j)
    (sub : ∀ i, i ∈ m ∨ i ∈ bill U s g ∨ i ∈ F.map p → i ∈ R) :
    m.length + price U (fun i => (s i).length) + F.length ≤ R.length := by
  have e := distinctBill b t uniq
  have d := mapped F c (g:=p) each
  have r := debit a e d (by
    intro x y h
    obtain ⟨i,_,v⟩ := List.mem_flatMap.mp h
    obtain ⟨l,v0,rfl⟩ := List.mem_map.mp v
    exact mainSlot i l v0 y) (by
    intro x y h
    obtain ⟨i,p0,rfl⟩ := List.mem_map.mp h
    exact mainPay i p0 y) (by
    intro x y h
    obtain ⟨j,p0,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,_,v⟩ := List.mem_flatMap.mp y
    obtain ⟨l,p1,eq⟩ := List.mem_map.mp v
    exact sep i l p1 j p0 eq) sub
  rwa [billSize,List.length_map] at r

theorem forbidden {k : List V} {cap : List C} {g : V → C}
    (d : k.Nodup) (p : ∀ i ∈ k, ∀ j ∈ k, g i = g j → i = j) (q : cap.length < k.length) :
    ¬ ∀ i ∈ k, g i ∈ cap := by
  intro h
  have a : k.map g ⊆ cap := by
    intro x e
    obtain ⟨i,z,rfl⟩ := List.mem_map.mp e
    exact h _ z
  have u := (mapped k d p).length_le_of_subset a
  rw [List.length_map] at u
  omega

end LayerPrice
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.LayerPrice.billMember
#print axioms Spectrum.History.Counter.LayerPrice.billSize
#print axioms Spectrum.History.Counter.LayerPrice.mapped
#print axioms Spectrum.History.Counter.LayerPrice.distinctBill
#print axioms Spectrum.History.Counter.LayerPrice.debit
#print axioms Spectrum.History.Counter.LayerPrice.lower
#print axioms Spectrum.History.Counter.LayerPrice.forbidden
