import Std

/- Guarded realization over an externally supplied semantic graph.
   A query is specified only when fresh. The two views may differ. -/
namespace GuardCover

structure Spec (Q E V W : Type) where
  root : Q
  query : Q → E → Prop
  allow : Q → E → Bool
  next : Q → E → Q
  readG : Q → E → V
  readU : Q → E → W

structure Impl (E V W K : Type) where
  init : K
  guard : K → E → V → Bool
  update : K → E → W → K

variable {Q E V W K : Type} (s : Spec Q E V W) (m : Impl E V W K)

inductive Seen (s : Spec Q E V W) (m : Impl E V W K) : Q → K → Prop
  | root : Seen s m s.root m.init
  | step {q k e} : Seen s m q k → s.query q e → s.allow q e = true →
      Seen s m (s.next q e) (m.update k e (s.readU q e))

def Exact : Prop :=
  ∀ q k e, Seen s m q k → s.query q e →
    m.guard k e (s.readG q e) = s.allow q e

structure Closed (S : Q → K → Prop) : Prop where
  start : ∃ k, S s.root k
  compatible : ∀ q r k e, S q k → S r k → s.query q e → s.query r e →
    s.readG q e = s.readG r e → s.allow q e = s.allow r e
  stable : ∀ k e w, ∃ d, ∀ q, S q k → s.query q e → s.allow q e = true →
    s.readU q e = w → S (s.next q e) d

theorem necessity (h : Exact s m) : Closed s (Seen s m) where
  start := ⟨_, .root⟩
  compatible := by
    intro q r k e a b f g eq
    rw [← h q k e a f, ← h r k e b g, eq]
  stable := by
    intro k e w
    refine ⟨m.update k e w, ?_⟩
    intro q a f g eq
    rw [← eq]
    exact .step a f g

theorem sufficiency (S : Q → K → Prop) (h : Closed s S) :
    ∃ M : Impl E V W K, Exact s M := by
  classical
  obtain ⟨i, hi⟩ := h.start
  let u := fun k e w => Classical.choose (h.stable k e w)
  let g := fun k e v => decide (∃ q, S q k ∧ s.query q e ∧
    s.readG q e = v ∧ s.allow q e = true)
  let M : Impl E V W K := ⟨i,g,u⟩
  have inv : ∀ q k, Seen s M q k → S q k := by
    intro q k a
    induction a with
    | root => exact hi
    | @step q k e _ f b ih =>
      exact Classical.choose_spec (h.stable k e (s.readU q e)) q ih f b rfl
  refine ⟨M, ?_⟩
  intro q k e a f
  have b := inv q k a
  change g k e (s.readG q e) = s.allow q e
  unfold g
  cases eq : s.allow q e with
  | true => exact decide_eq_true ⟨q,b,f,rfl,eq⟩
  | false =>
    apply decide_eq_false
    rintro ⟨r,d,t,v,z⟩
    have x := h.compatible r q k e d b t f v
    simp [z,eq] at x

theorem representation :
    (∃ M : Impl E V W K, Exact s M) ↔ (∃ S : Q → K → Prop, Closed s S) :=
  ⟨fun ⟨M,h⟩ => ⟨_,necessity s M h⟩,fun ⟨S,h⟩ => sufficiency s S h⟩

-- For the split witness, a two-value implementation must separate
-- cab and cba. The remaining inputs are precisely the local constraints.
theorem split_forced (empty b c ba bc ca cb cab cba : Fin 2)
    (ec : empty ≠ c) (bba : b ≠ ba) (bbc : b ≠ bc) (diff : bc ≠ cb)
    (left : ca = empty → cab = b) (right : ca = c → cab = cb)
    (last : b = cb → ba = cba) : cab ≠ cba := by
  have same : b = cb := by omega
  have first : cab = b := by
    by_cases e : ca = empty
    · exact left e
    · exact (right (by omega)).trans same.symm
  rw [first, ← last same]
  exact bba

#print axioms representation
#print axioms split_forced
end GuardCover


namespace GuardCover
-- Set-determined model. We use a guard conflict at a and at c,
-- then the update constraints at a and b.
theorem set_split (empty b c ba ca cb cab cba : Fin 2)
    (eb : empty ≠ b) (ec : empty ≠ c) (ecb : empty ≠ cb)
    (x : b ≠ ba) (u : b = c → ba = ca) (v : b = cb → ba = cba)
    (w : empty = ca → b = cab) : cab ≠ cba := by
  have bc : b = c := by omega
  have bcb : b = cb := by omega
  have bac := u bc
  have ca0 : empty = ca := by omega
  rw [← w ca0, ← v bcb]
  exact x

-- The isolated query-conflict graph on a product of independent
-- set-determined components is exactly the disjunctive product.
def edge (s : Spec Q E V W) (x y : Q) : Prop :=
  ∃ e, s.query x e ∧ s.query y e ∧ s.readG x e = s.readG y e ∧
    s.allow x e ≠ s.allow y e

def parallel (s : Spec Q E V W) (t : Spec A B C D) :
    Spec (Q × A) (E ⊕ B) (V ⊕ C) (Q × A) where
  root := (s.root,t.root)
  query x := Sum.elim (s.query x.1) (t.query x.2)
  allow x := Sum.elim (s.allow x.1) (t.allow x.2)
  next x := Sum.elim (fun e => (s.next x.1 e,x.2)) (fun e => (x.1,t.next x.2 e))
  readG x := Sum.elim (fun e => .inl (s.readG x.1 e)) (fun e => .inr (t.readG x.2 e))
  readU x _ := x

theorem product_edge (s : Spec Q E V W) (t : Spec A B C D) (x y : Q × A) :
    edge (parallel s t) x y ↔ edge s x.1 y.1 ∨ edge t x.2 y.2 := by
  constructor
  · rintro ⟨e,h⟩
    cases e with
    | inl e => exact Or.inl ⟨e,by simpa [parallel] using h⟩
    | inr e => exact Or.inr ⟨e,by simpa [parallel] using h⟩
  · rintro (⟨e,h⟩|⟨e,h⟩)
    · exact ⟨.inl e,by simpa [parallel] using h⟩
    · exact ⟨.inr e,by simpa [parallel] using h⟩

#print axioms set_split
#print axioms product_edge
end GuardCover

namespace GuardCover
-- Full update can read the entire semantic vertex. Reachable excludes
-- spurious vertices. In applications Q is the observed set C.
inductive Path (s : Spec Q E V W) : Q → Prop
  | root : Path s s.root
  | step {q e} : Path s q → s.query q e → s.allow q e = true → Path s (s.next q e)

theorem coloring (s : Spec Q E V W) (K : Type)
    (reach : ∀ q, Path s q)
    (full : ∀ q r e, s.readU q e = s.readU r e → q = r) :
    (∃ M : Impl E V W K, Exact s M) ↔
    (∃ c : Q → K, ∀ x y, edge s x y → c x ≠ c y) := by
  classical
  constructor
  · rintro ⟨m,h⟩
    have got : ∀ q, ∃ k, Seen s m q k := by
      intro q
      induction reach q with
      | root => exact ⟨_,.root⟩
      | step _ a b ih =>
        obtain ⟨k,hk⟩ := ih
        exact ⟨_,.step hk a b⟩
    let c := fun q => Classical.choose (got q)
    refine ⟨c,?_⟩
    rintro x y ⟨e,f,g,v,d⟩ eq
    have hx : Seen s m x (c x) := Classical.choose_spec (got x)
    have hy : Seen s m y (c y) := Classical.choose_spec (got y)
    rw [eq] at hx
    exact d ((necessity s m h).compatible x y _ e hx hy f g v)
  · rintro ⟨c,h⟩
    apply sufficiency s (fun q k => c q = k)
    constructor
    · exact ⟨_,rfl⟩
    · intro q r k e a b f g eq
      apply Classical.byContradiction; intro d
      exact h q r ⟨e,f,g,eq,d⟩ (a.trans b.symm)
    · intro k e w
      by_cases ex : ∃ q, s.readU q e = w
      · obtain ⟨r,hr⟩ := ex
        refine ⟨c (s.next r e),?_⟩
        intro q _ _ _ eq
        rw [full q r e (eq.trans hr.symm)]
      · refine ⟨k,?_⟩
        intro q _ _ _ eq
        exact False.elim (ex ⟨q,eq⟩)

#print axioms coloring
end GuardCover


namespace GuardCover
-- If adjacent states have identical C and code, they induce a
-- bisimulation. Reduced excludes all such pairs of distinct vertices.
def Bisim (s : Spec Q E V W) (R : Q → Q → Prop) : Prop :=
  ∀ x y, R x y → ∀ e, s.query x e → s.allow x e = s.allow y e ∧
    (s.allow x e = true → R (s.next x e) (s.next y e))

structure Config (s : Spec Q E V W) (f : Q → F) : Prop where
  fresh : ∀ x y e, f x = f y → (s.query x e ↔ s.query y e)
  observe : ∀ x y e, f x = f y → s.readG x e = s.readG y e
  write : ∀ x y e, s.readU x e = s.readU y e ↔ f x = f y
  step : ∀ x y e, f x = f y → s.query x e → s.allow x e = true →
    s.allow y e = true → f (s.next x e) = f (s.next y e)
  reduced : ∀ R, Bisim s R → ∀ x y, R x y → f x = f y → x = y

theorem fibre_coloring (s : Spec Q E V W) (K : Type) (f : Q → F)
    (cfg : Config s f) (reach : ∀ q, Path s q) :
    (∃ M : Impl E V W K, Exact s M) ↔
    (∃ c : Q → K, ∀ x y, edge s x y ∨ (f x = f y ∧ x ≠ y) → c x ≠ c y) := by
  classical
  constructor
  · rintro ⟨m,h⟩
    have got : ∀ q, ∃ k, Seen s m q k := by
      intro q
      induction reach q with
      | root => exact ⟨_,.root⟩
      | step _ a b ih =>
        obtain ⟨k,hk⟩ := ih
        exact ⟨_,.step hk a b⟩
    let c := fun q => Classical.choose (got q)
    let R := fun x y => f x = f y ∧ ∃ k, Seen s m x k ∧ Seen s m y k
    have bis : Bisim s R := by
      rintro x y ⟨a,k,b,d⟩ e t
      have ty := (cfg.fresh x y e a).mp t
      have eq := (necessity s m h).compatible x y k e b d t ty (cfg.observe x y e a)
      refine ⟨eq,?_⟩
      intro u
      have uy := eq.symm.trans u
      refine ⟨cfg.step x y e a t u uy,_,.step b t u,?_⟩
      rw [(cfg.write x y e).mpr a]
      exact .step d ty uy
    refine ⟨c,?_⟩
    intro x y bad eq
    have hx : Seen s m x (c x) := Classical.choose_spec (got x)
    have hy : Seen s m y (c y) := Classical.choose_spec (got y)
    rw [eq] at hx
    rcases bad with ⟨e,a,b,v,d⟩|⟨a,d⟩
    · exact d ((necessity s m h).compatible x y _ e hx hy a b v)
    · exact d (cfg.reduced R bis x y ⟨a,_,hx,hy⟩ a)
  · rintro ⟨c,h⟩
    apply sufficiency s (fun q k => c q = k)
    constructor
    · exact ⟨_,rfl⟩
    · intro q r k e a b u v eq
      apply Classical.byContradiction
      intro d
      exact h q r (.inl ⟨e,u,v,eq,d⟩) (a.trans b.symm)
    · intro k e w
      by_cases ex : ∃ q, c q = k ∧ s.readU q e = w
      · obtain ⟨r,cr,hr⟩ := ex
        refine ⟨c (s.next r e),?_⟩
        intro q cq _ _ eq
        have same : q = r := by
          apply Classical.byContradiction
          intro ne
          exact h q r (.inr ⟨(cfg.write q r e).mp (eq.trans hr.symm),ne⟩)
            (cq.trans cr.symm)
        rw [same]
      · refine ⟨k,?_⟩
        intro q cq _ _ eq
        exact False.elim (ex ⟨q,cq,eq⟩)
#print axioms fibre_coloring
end GuardCover
