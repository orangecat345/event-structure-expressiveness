import EntryForcing
namespace Spectrum.History.Counter
namespace Early

/-- Two fresh labels in addition to all indexed rows. -/
theorem twoBeyond {m n : Nat} (main : Fin m → Fin n) (inj : Function.Injective main)
    {x y : Fin n} (p : Spare main x) (q : Spare main y) (d : x ≠ y) : m + 2 ≤ n := by
  let L := (List.finRange m).map main
  have h : L.Nodup :=
    List.Pairwise.map main (fun _ _ u e => u (inj e)) (List.nodup_finRange m)
  have hx : x ∉ L := by
    intro u
    obtain ⟨i,_,e⟩ := List.mem_map.mp u
    exact p i e.symm
  have hy : y ∉ L := by
    intro u
    obtain ⟨i,_,e⟩ := List.mem_map.mp u
    exact q i e.symm
  have hxy : (x :: y :: L).Nodup :=
    List.nodup_cons.mpr ⟨by simp [d,hx],List.nodup_cons.mpr ⟨hy,h⟩⟩
  have v := hxy.length_le_of_subset (l₂ := List.finRange n)
    (fun {_} _ => List.mem_finRange _)
  simpa [L] using v

/-- A fragment of the controller contract at the lifted representative 556/26.
The index of a physical mixed point is 269, 270 or 271. -/
structure Ports {C : Type} (main : Fin 51 → C) (atPoint : Nat → C → Prop)
    (reg left right : C → C) : Prop where
  /-- A registration out of the primary twin row cannot supply the exceptional target. -/
  alpha : (∃ a, Spare main a ∧ reg a = main 7) ∨
    ∃ b, atPoint 271 b ∧ left b = main 7
  beta : (∃ a, Spare main a ∧ reg a = main 5) ∨
    ∃ b, atPoint 271 b ∧ right b = main 5
  gammaRow : ∀ b, atPoint 271 b → b = main 13 ∨ Spare main b
  gammaIn : ∀ b, atPoint 271 b → ∃ a, atPoint 12 a ∧ reg a = b
  onlyDouble : ∀ a, atPoint 12 a → reg a ≠ main 13 → Spare main a
  separated : ∀ a b, atPoint 12 a → atPoint 271 b → a ≠ b
  atLeft : left (main 13) = main 4
  atRight : right (main 13) = main 4

variable {C : Type} {main : Fin 51 → C} {atPoint : Nat → C → Prop}
    {reg left right : C → C}

theorem extraPair (h : Ports main atPoint reg left right)
    {b : C} (t : atPoint 271 b) (q : b ≠ main 13) :
    ∃ x y, Spare main x ∧ Spare main y ∧ x ≠ y := by
  obtain ⟨a,u,rfl⟩ := h.gammaIn b t
  exact ⟨_,_,h.onlyDouble a u q,(h.gammaRow _ t).resolve_left q,h.separated a _ u t⟩

theorem twoSources (inj : Function.Injective main) (h : Ports main atPoint reg left right) :
    ∃ x y, Spare main x ∧ Spare main y ∧ x ≠ y := by
  rcases h.alpha with ⟨x,hx,ex⟩ | ⟨b,t,q⟩
  · rcases h.beta with ⟨y,hy,ey⟩ | ⟨b,t,q⟩
    · refine ⟨x,y,hx,hy,?_⟩
      intro e
      have a : (7 : Fin 51) = 5 := inj (ex.symm.trans ((congrArg reg e).trans ey))
      exact (by decide : (7 : Fin 51) ≠ 5) a
    · apply extraPair h t
      intro e
      subst b
      exact (by decide : (4 : Fin 51) ≠ 5) (inj (h.atRight.symm.trans q))
  · apply extraPair h t
    intro e
    subst b
    exact (by decide : (4 : Fin 51) ≠ 7) (inj (h.atLeft.symm.trans q))

theorem liftedPrice {n : Nat} {primary : Fin 51 → Fin n} {occ : Nat → Fin n → Prop}
    {t l r : Fin n → Fin n} (inj : Function.Injective primary)
    (h : Ports primary occ t l r) : 53 ≤ n := by
  obtain ⟨x,y,p,q,d⟩ := twoSources inj h
  exact twoBeyond primary inj p q d

theorem commonReturnRows :
    let source := [5,6,9,10,84,88,100,104,148,152,164,168]
    let target := [1,2,80,96,144,160]
    (source.filter (fun x : Nat => x.testBit 2)).map (fun x => x - 4) = target ∧
    (source.filter (fun x : Nat => x.testBit 3)).map (fun x => x - 8) = target ∧
    (243 : Nat).testBit 2 = false ∧ (243 : Nat).testBit 3 = false := by
  decide

end Early
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Early.twoBeyond
#print axioms Spectrum.History.Counter.Early.extraPair
#print axioms Spectrum.History.Counter.Early.twoSources
#print axioms Spectrum.History.Counter.Early.liftedPrice
#print axioms Spectrum.History.Counter.Early.commonReturnRows
