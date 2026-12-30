import ControllerAudit

/-!
Independent interleaving with disjoint event tags and both component outputs
always visible. The greatest direct certificate and the reset-reachable
relation factor separately. No synchronization or free auxiliary sensor.
-/
namespace ControllerAudit
namespace Product

variable {C S A O B T E P : Type}
variable (D : Device C S A O) (F : Device B T E P)

/-- Greatest relation among direct certificates. Empty if none exists. -/
def MaxRel (c : C) (s : S) : Prop :=
  ∃ R, Certificate D R ∧ R c s

theorem max_certificate (ok : Correct D) : Certificate D (MaxRel D) where
  start := ⟨Reach D, complete D ok, .start⟩
  agree c s h := by
    obtain ⟨_, r, mem⟩ := h
    exact r.agree c s mem
  step c s h a d edge := by
    obtain ⟨R, r, mem⟩ := h
    obtain ⟨t, he, hm⟩ := r.step c s mem a d edge
    exact ⟨t, he, R, r, hm⟩

def independent : Device (C × B) (S × T) (A ⊕ E) (O × P) where
  resetCut := (D.resetCut, F.resetCut)
  resetCode := (D.resetCode, F.resetCode)
  legal p a q := match a with
    | .inl l => D.legal p.1 l q.1 ∧ p.2 = q.2
    | .inr r => F.legal p.2 r q.2 ∧ p.1 = q.1
  next s a := match a with
    | .inl l => (D.next s.1 l).map (fun x => (x,s.2))
    | .inr r => (F.next s.2 r).map (fun y => (s.1,y))
  expected p := (D.expected p.1,F.expected p.2)
  output s := (D.output s.1,F.output s.2)

def pair (R : C → S → Prop) (U : B → T → Prop) (p : C × B) (s : S × T) : Prop :=
  R p.1 s.1 ∧ U p.2 s.2

theorem together {R : C → S → Prop} {U : B → T → Prop}
    (r : Certificate D R) (u : Certificate F U) :
    Certificate (independent D F) (pair R U) where
  start := ⟨r.start,u.start⟩
  agree c s h := Prod.ext (r.agree _ _ h.1) (u.agree _ _ h.2)
  step := by
    rintro ⟨c,b⟩ ⟨s,t⟩ ⟨hr,hu⟩ a ⟨d,k⟩ edge
    cases a with
    | inl l =>
      change D.legal c l d ∧ b = k at edge
      obtain ⟨move,rfl⟩ := edge
      obtain ⟨x,eq,hx⟩ := r.step c s hr l d move
      exact ⟨(x,t), by simp [independent,eq], hx, hu⟩
    | inr a =>
      change F.legal b a k ∧ c = d at edge
      obtain ⟨move,rfl⟩ := edge
      obtain ⟨y,eq,hy⟩ := u.step b t hu a k move
      exact ⟨(s,y), by simp [independent,eq], hr, hy⟩

variable {R : C × B → S × T → Prop}

theorem left (r : Certificate (independent D F) R) :
    Certificate D (fun c s => ∃ b t, R (c,b) (s,t)) where
  start := ⟨_,_,r.start⟩
  agree := by
    rintro c s ⟨b,t,h⟩
    exact congrArg Prod.fst (r.agree (c,b) (s,t) h)
  step := by
    rintro c s ⟨b,t,h⟩ a d e
    obtain ⟨⟨x,y⟩,eq,mem⟩ := r.step (c,b) (s,t) h (.inl a) (d,b) ⟨e,rfl⟩
    refine ⟨x,?_,b,y,mem⟩
    change (D.next s a).map (fun i => (i,t)) = some (x,y) at eq
    cases u : D.next s a with
    | none => simp [u] at eq
    | some i =>
      rw [u] at eq
      exact congrArg some (congrArg Prod.fst (Option.some.inj eq))

theorem right (r : Certificate (independent D F) R) :
    Certificate F (fun b t => ∃ c s, R (c,b) (s,t)) where
  start := ⟨_,_,r.start⟩
  agree := by
    rintro b t ⟨c,s,h⟩
    exact congrArg Prod.snd (r.agree (c,b) (s,t) h)
  step := by
    rintro b t ⟨c,s,h⟩ a k e
    obtain ⟨⟨x,y⟩,eq,mem⟩ := r.step (c,b) (s,t) h (.inr a) (c,k) ⟨e,rfl⟩
    refine ⟨y,?_,c,x,mem⟩
    change (F.next t a).map (fun i => (s,i)) = some (x,y) at eq
    cases u : F.next t a with
    | none => simp [u] at eq
    | some i =>
      rw [u] at eq
      exact congrArg some (congrArg Prod.snd (Option.some.inj eq))

theorem max_product (c : C) (b : B) (s : S) (t : T) :
    MaxRel (independent D F) (c,b) (s,t) ↔ MaxRel D c s ∧ MaxRel F b t := by
  constructor
  · rintro ⟨_,h,m⟩
    exact ⟨⟨_,left D F h,b,t,m⟩,⟨_,right D F h,c,s,m⟩⟩
  · rintro ⟨⟨_,r,h⟩,⟨_,u,k⟩⟩
    exact ⟨_,together D F r u,h,k⟩

theorem projections {c : C × B} {s : S × T} (h : Reach (independent D F) c s) :
    pair (Reach D) (Reach F) c s := by
  induction h with
  | start => exact ⟨.start,.start⟩
  | @fire c d s t a _ legal next ih =>
    rcases c with ⟨c,b⟩
    rcases d with ⟨d,k⟩
    rcases s with ⟨s,u⟩
    cases a with
    | inl l =>
      change D.legal c l d ∧ b = k at legal
      obtain ⟨edge,rfl⟩ := legal
      change (D.next s l).map (fun x => (x,u)) = some t at next
      cases e : D.next s l with
      | none => simp [e] at next
      | some x =>
        rw [e] at next
        cases Option.some.inj next
        exact ⟨.fire ih.1 edge e, ih.2⟩
    | inr r =>
      change F.legal b r k ∧ c = d at legal
      obtain ⟨edge,rfl⟩ := legal
      change (F.next u r).map (fun y => (s,y)) = some t at next
      cases e : F.next u r with
      | none => simp [e] at next
      | some y =>
        rw [e] at next
        cases Option.some.inj next
        exact ⟨ih.1,.fire ih.2 edge e⟩

theorem interleave {c : C} {s : S} {b : B} {t : T} (x : Reach D c s) (y : Reach F b t) :
    Reach (independent D F) (c,b) (s,t) := by
  induction y with
  | start =>
    induction x with
    | start => exact .start
    | @fire _ _ _ _ a _ edge next ih =>
      exact .fire (a:=.inl a) ih ⟨edge,rfl⟩ (by simp [independent,next])
  | @fire _ _ _ _ a _ edge next ih =>
    exact .fire (a:=.inr a) ih ⟨edge,rfl⟩ (by simp [independent,next])

theorem reach_product (c : C) (b : B) (s : S) (t : T) :
    Reach (independent D F) (c,b) (s,t) ↔ Reach D c s ∧ Reach F b t :=
  ⟨fun h => projections D F h, fun h => interleave D F h.1 h.2⟩

/-- Exact test for keeping a fixed relation after changing an update rule.
The premise freezes reset and observations at the level of this relation. -/
def permitted (R : C → S → Prop) (s : S) (a : A) (t : S) : Prop :=
  ∀ c d, R c s → D.legal c a d → R d t

theorem rewrite_iff (R : C → S → Prop)
    (root : R D.resetCut D.resetCode) (lab : ∀ c s, R c s → D.output s = D.expected c) :
    Certificate D R ↔
    ∀ s a, (∃ c d, R c s ∧ D.legal c a d) →
      ∃ t, D.next s a = some t ∧ permitted D R s a t := by
  constructor
  · rintro r s a ⟨c,d,h,e⟩
    obtain ⟨t,eq,_⟩ := r.step c s h a d e
    refine ⟨t,eq,?_⟩
    intro p q mem edge
    obtain ⟨u,eu,hu⟩ := r.step p s mem a q edge
    cases Option.some.inj (eu.symm.trans eq)
    exact hu
  · intro allowed
    refine ⟨root,lab,?_⟩
    intro c s h a d e
    obtain ⟨t,eq,p⟩ := allowed s a ⟨c,d,h,e⟩
    exact ⟨t,eq,p c d h e⟩

#print axioms max_certificate
#print axioms together
#print axioms left
#print axioms right
#print axioms max_product
#print axioms projections
#print axioms interleave
#print axioms reach_product
#print axioms rewrite_iff
end Product
end ControllerAudit
