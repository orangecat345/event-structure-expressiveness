import Private
import Consensus
namespace WM
variable {I : Type} [DecidableEq I]

def counterMachine (e : I → Bool) : Machine e (State I) where
  live s x := Valid e s ∧ s=x
  root := empty
  init := ⟨by simp [Valid,empty,free],rfl⟩
  valid h := h.1
  allow := Enabled e
  correct := by rintro s _ ⟨_,rfl⟩ _; exact Iff.rfl
  update := next
  move := by rintro s _ a ⟨ok,rfl⟩ h; exact ⟨closed ok h,rfl⟩

def phaseMachine (e : I → Bool) : Machine e (Code I) where
  live s x := Valid e s ∧ s=unpack x
  root := fun _ => false
  init := ⟨by simp [Valid,empty,free],rfl⟩
  valid h := h.1
  allow x := Enabled e (unpack x)
  correct := by rintro s x ⟨_,rfl⟩ _; exact Iff.rfl
  update := toggle
  move := by rintro _ x a ⟨ok,rfl⟩ h; exact ⟨closed ok h,(toggle_step x a e h).symm⟩

theorem phaseOwned (e : I → Bool) : (phaseMachine e).Owned := by
  intro _ _ _ _ _ _ ne
  simp [phaseMachine,toggle,ne]

namespace Machine
variable {e : I → Bool} (m : Machine e (Code I))

theorem onRun {s x} (h : m.Run s x) : m.live s x := by
  induction h with
  | init => exact m.init
  | step _ k ih => exact m.move ih k

def reachable : Machine e (Code I) where
  live := m.Run
  root := m.root
  init := .init
  valid h := m.valid (m.onRun h)
  allow := m.allow
  correct h := m.correct (m.onRun h)
  update := m.update
  move h k := .step h k

variable (l : List I) (covers : ∀ i, i ∈ l)
include covers

theorem complete (own : m.Owned) (rst : m.root=fun _ => false)
    (x : Code I) (ok : Valid e (unpack x)) : m.Run (unpack x) x := by
  have fillQ : ∀ z y dst, m.Run ⟨fun _ => false,z⟩ y → Valid e ⟨dst,z⟩ →
          ∃ w, m.Run ⟨dst,z⟩ w ∧ w .post=y .post := by
    intro z y dst h val
    refine m.reachable.fill (dst:=dst) (s:=⟨fun _ => false,z⟩) (x:=y) h (by simp)
      val (fun w => w .post=y .post) rfl ?_ l (fun i _ _ => covers i)
    intro i _ _ s v hv hi eq
    exact (own _ _ _ (m.onRun hv) hi .post (by simp)).trans eq
  have finish : ∀ y, m.Run empty y → ∃ w, m.Run wait0 w ∧ w .post = !(y .post) := by
    intro y h
    obtain ⟨v,hv,eq⟩ := fillQ false y (fun _ => true) h (by simp [Valid])
    have k : Enabled e full .post := by simp [Enabled,full,free]
    refine ⟨_,Run.step hv k,?_⟩
    rw [m.forced own (m.onRun hv) k]
    simp [toggle,eq]
  have vacant : ∀ y, m.Run wait0 y → ∃ w, m.Run empty w ∧ w .post = y .post := by
    intro y h
    exact ⟨_,Run.step (a:=.back) h rfl,own _ _ .back (m.onRun h) rfl .post (by simp)⟩
  have start : ∀ q, ∃ y, m.Run empty y ∧ y .post=q := by
    intro q
    cases q with
    | false => exact ⟨_,.init,by rw [rst]⟩
    | true =>
      obtain ⟨v,hv,p⟩ := finish _ .init
      obtain ⟨w,hw,r⟩ := vacant _ hv
      exact ⟨w,hw,by rw [r,p,rst]; rfl⟩
  have both : ∀ z q, ∃ y, m.Run ⟨fun _ => false,z⟩ y ∧ y .post=q := by
    intro z q
    cases z with
    | false => exact start q
    | true =>
      obtain ⟨v,hv,eq⟩ := start (!q)
      obtain ⟨w,hw,p⟩ := finish v hv
      exact ⟨w,hw,by simp [p,eq]⟩
  obtain ⟨v,hv,ev⟩ := both (unpack x).busy (x .post)
  obtain ⟨w,hw,ew⟩ := fillQ _ v (unpack x).got hv ok
  have de : unpack w=unpack x := (m.reconstruct own rst hw).2
  have wx : w=x := by
    calc
      w = pack (unpack w) (w .post) := (pack_unpack w).symm
      _ = x := by rw [de,ew,ev,pack_unpack]
  exact wx ▸ hw

theorem ack_characterization (own : m.Owned) (rst : m.root=fun _ => false) :
    (∀ s x, m.Run s x → (m.allow x .post ↔ muller false x ≠ x .post)) ↔
    ∃ i, e i=false := by
  constructor
  · intro same
    apply (drop_iff e).mp
    intro x ok
    have r := m.complete l covers own rst x ok
    exact (same _ _ r).symm.trans (m.correct (m.onRun r) .post)
  · exact fun d _ _ h => (m.decision own rst h).2 d

theorem ack_indispensable (own : m.Owned) (rst : m.root=fun _ => false)
    (early : ∀ i, e i=true) (q : Bool) :
    ∃ x y, m.Run (unpack x) x ∧ m.Run (unpack y) y ∧
      x .post=q ∧ y .post=q ∧ (∀ i, x (.input i)=y (.input i)) ∧
      m.allow x .post ∧ ¬m.allow y .post := by
  obtain ⟨x,y,hx,hy,f,g,eq,u,v⟩ := invisible_ack e early q
  have rx := m.complete l covers own rst x hx
  have ry := m.complete l covers own rst y hy
  exact ⟨x,y,rx,ry,f,g,eq,(m.correct (m.onRun rx) .post).mpr u,
         fun a => v ((m.correct (m.onRun ry) .post).mp a)⟩
end Machine
end WM
#print axioms WM.phaseOwned
#print axioms WM.Machine.complete
#print axioms WM.Machine.ack_characterization
#print axioms WM.Machine.ack_indispensable

