import Std
namespace Spectrum.History.Counter
namespace AllSeen

variable {P I A : Type}

/-- A family of maximal supports with named partial updates. -/
structure Labels (R : I → P → Prop) (ok : P → P → Prop) (go : A → P → P → Prop) : Prop where
  covers : ∀ p, ∃ i, R i p
  apart : ∀ i x y, R i x → R i y → ok x y
  width : ∀ x i j k, R i x → R j x → R k x → i = j ∨ i = k ∨ j = k
  stable : ∀ i a, ∃ j, ∀ x y, R i x → go a x y → R j y

structure Between (R L U : I → P → Prop) : Prop where
  lo : ∀ i x, L i x → R i x
  hi : ∀ i x, R i x → U i x

def Target (L U : I → P → Prop) (go : A → P → P → Prop)
    (i : I) (a : A) (j : I) :=
  ∀ x y, L i x → go a x y → U j y

variable {ok : P → P → Prop} {go : A → P → P → Prop} {R L U : I → P → Prop}
variable (h : Labels R ok go) (e : Between R L U)
include h e

theorem upperSeparated (i : I) (x y : P) (hx : L i x) (f : ¬ok x y) : ¬ R i y :=
  fun r => f (h.apart i x y (e.lo i x hx) r)

theorem twoForced (i j k : I) (x : P) (a : L i x) (b : L j x)
    (d : i ≠ j) (u : i ≠ k) (v : j ≠ k) : ¬ R k x := by
  intro c
  rcases h.width x i j k (e.lo i x a) (e.lo j x b) c with g|g|g
  · exact d g
  · exact u g
  · exact v g

theorem someOwner (x : P) : ∃ i, U i x := by
  obtain ⟨i,k⟩ := h.covers x
  exact ⟨i,e.hi i x k⟩

theorem forceOwner (i : I) (x : P) (one : ∀ j, U j x → j=i) : R i x := by
  obtain ⟨j,p⟩ := h.covers x
  rw [← one j (e.hi j x p)]
  exact p

theorem targetExists (i : I) (a : A) :
    ∃ j, Target L U go i a j ∧ ∀ x y, R i x → go a x y → R j y := by
  obtain ⟨j,s⟩ := h.stable i a
  exact ⟨j,fun x y l g => e.hi j y (s x y (e.lo i x l) g),s⟩

theorem forcedImage (i j : I) (a : A)
    (unique : ∀ b, Target L U go i a b → b=j)
    (x y : P) (p : L i x) (g : go a x y) : R j y := by
  obtain ⟨b,t,s⟩ := targetExists h e i a
  rw [← unique b t]
  exact s x y (e.lo _ _ p) g

theorem noAdmissibleImage (i : I) (a : A) (x y : P) (g : go a x y)
    (none : ∀ j, Target L U go i a j → ¬ U j y) : ¬ R i x := by
  intro p
  obtain ⟨j,t,s⟩ := targetExists h e i a
  exact none j t (e.hi j y (s x y p g))

theorem closeStep (L' U' : I → P → Prop)
    (add : ∀ j y, L' j y →
      L j y ∨ (∀ b, U b y → b=j) ∨
      ∃ i a x, L i x ∧ go a x y ∧ ∀ b, Target L U go i a b → b=j)
    (remove : ∀ i x, U i x → ¬ U' i x →
       (∃ y, L i y ∧ ¬ ok y x) ∨
       (∃ j k, L j x ∧ L k x ∧ j ≠ k ∧ j ≠ i ∧ k ≠ i) ∨
       (∃ a y, go a x y ∧ ∀ j, Target L U go i a j → ¬ U j y)) :
    Between R L' U' := by
  constructor
  · intro j y v
    rcases add j y v with l|u|⟨i,a,x,t,g,f⟩
    · exact e.lo _ _ l
    · exact forceOwner h e j y u
    · exact forcedImage h e i j a f x y t g
  · intro i x r
    apply Classical.byContradiction
    intro n
    rcases remove i x (e.hi i x r) n with ⟨y,l,f⟩|⟨j,k,p,q,d,t,u⟩|⟨a,y,g,m⟩
    · exact upperSeparated h e i y x l f r
    · exact twoForced h e j k i x p q d t u r
    · exact noAdmissibleImage h e i a x y g m r

end AllSeen
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.AllSeen.upperSeparated
#print axioms Spectrum.History.Counter.AllSeen.twoForced
#print axioms Spectrum.History.Counter.AllSeen.someOwner
#print axioms Spectrum.History.Counter.AllSeen.forceOwner
#print axioms Spectrum.History.Counter.AllSeen.targetExists
#print axioms Spectrum.History.Counter.AllSeen.forcedImage
#print axioms Spectrum.History.Counter.AllSeen.noAdmissibleImage
#print axioms Spectrum.History.Counter.AllSeen.closeStep
