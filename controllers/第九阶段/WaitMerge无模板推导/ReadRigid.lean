import ReadCount
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}


variable (g : Gap D)
theorem ix {s x} (live : M.live s x) (ok : Enabled e s (.input i)) :
    D.dir x (.input i) ∈ D.pins (.input i) :=
  pin D _ (D.step live ok) (by
    rw [(D.right live _).mpr ok]
    have l : D.gate (.input i) (M.update x (.input i))=false := by
      simpa [Enabled,next,put] using D.right (M.move live ok) (.input i)
    rw [l];decide)

theorem keepOther {s x} (live : M.live s x) (ok : Enabled e s (.input i)) (ne : j≠i) :
    D.gate (.input j) x = D.gate (.input j) (M.update x (.input i)) := by
  rw [Bool.eq_iff_iff,D.right live,D.right (M.move live ok)]
  simp [Enabled,next,put,ne]

theorem earlyOff (t : Tight D) (ear : e i=true) : g.a ∉ D.pins (.input i) :=
  changed D _ ((byLast D i).earlyXor ear (t.good i)) g.bh (by rw [g.bi,g.he,ear])

theorem carry (t : Tight D) (late : e j=false) {s x} (live : M.live s x)
    (ok : Enabled e s (.input i)) (ne : j≠i) :
    M.update x (.input i) g.a = x g.a := by
  have avoid : g.a ≠ D.dir x (.input i) := by
    intro eq
    cases ei : e i with
    | true => exact earlyOff g t ei (eq.symm ▸ ix live ok)
    | false =>
      have lj : IsLate D j:=⟨t.good j,late⟩
      have li : IsLate D i:=⟨t.good i,ei⟩
      have sj := diagLate g (byLast D j) lj (fixedA g lj t.sb _)
        (forcePrivate g (byLast D j) lj li ne t.sb)
      exact changed D _ sj (D.step live ok) (keepOther live ok ne) (eq ▸ g.ai late)
  rw [D.step live ok,away avoid]

theorem unchanged (t : Tight D) (late : e j=false) :
    ∃ z : Gap D, z.u g.a = g.h g.a := by
  have hold : g.first j g.a = g.h g.a := by rw [g.hi,away (g.ap _)]
  obtain ⟨y,hy,same⟩ := M.fill (dst:=fun _ => true) (g.took j) (by simp)
    (by simp [Valid,next,empty,free]) (fun x => x g.a=g.h g.a) hold
    (fun i neq _ s x live ok eq =>
      (carry g t late live ok (by intro he; rw [←he] at neq; simp [next,put] at neq)).trans eq)
    (List.finRange n) (fun i _ _ => List.mem_finRange _)
  exact ⟨⟨y,hy⟩,same⟩

include g in
theorem backXor (t : Tight D) (hn : 0<n) : Sensitive D .back := by
  by_cases h : ∀ i, e i=true
  · exact (allBack h hn t.sb).1
  obtain ⟨j,late⟩ : ∃ j, e j=false := by simpa using h
  have lj : IsLate D j:=⟨t.good j,late⟩
  obtain ⟨z,same⟩:=unchanged g t late
  have za : z.b g.a=g.h g.a := by rw [z.ub,fixedR g lj t.sb,away (g.ra hn).symm,same]
  have zb : z.b g.r ≠ g.h g.r := by
    intro eq
    have bad:=D.localEq .back z.b g.h (by
      intro c hc
      rcases backPins g hn t.sb _ hc with rfl'|rfl' <;> rw [rfl'] <;> assumption)
    rw [z.bbk,g.hbk] at bad
    contradiction
  apply linear D _ t.sb (g.zerosB hn t.sb)
  refine ⟨g.b,z.b,g.bbk,z.bbk,?_⟩
  intro c hc
  rcases backPins g hn t.sb _ hc with h'|h'
  · rw [h',za,g.bh,atI];simp
  · rw [h']
    rw [g.bh,away (g.ra hn)] at zb
    exact zb.symm

theorem awayB (t : Tight D) (hn : 0<n) {s x} (live : M.live s x)
    (ok : Enabled e s (.input i)) : D.dir x (.input i) ∉ D.pins .back := by
  apply changed D _ (backXor (D:=D) (byLast D i).gap t hn) (D.step live ok)
  rw [Bool.eq_iff_iff,D.right live,D.right (M.move live ok)]
  rfl

theorem inputPins (t : Tight D) (i : Fin n) :
    ∀ c ∈ D.pins (.input i), c=g.p i ∨ c=(if e i then g.r else g.a) := by
  have hn:=Nat.zero_lt_of_lt i.isLt
  have mem:=g.pi i
  cases hi : e i with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact pair D _ (t.good i) mem (g.ai hi) (g.ap i).symm
  | true =>
    simp only [↓reduceIte]
    exact pair D _ (t.good i) mem (g.ri hi) (fun h =>
      awayB t hn g.clear (emptyOK (i:=i)) (by change g.p i ∈ _; rw [h];exact g.rb))

theorem inputFixed (t : Tight D) {s x} (live : M.live s x)
    (ok : Enabled e s (.input i)) : D.dir x (.input i)=g.p i := by
  have h := awayB (D:=D) t (Nat.zero_lt_of_lt i.isLt) live ok
  exact (inputPins g t i _ (ix live ok)).resolve_right (fun eq => h (by
    rw [eq];split
    · exact g.rb
    · exact g.ab))

end WM.Read
#print axioms WM.Read.backXor
#print axioms WM.Read.inputFixed
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

variable (g : Gap D)

theorem notBack (t : Tight D) (i : Fin n) : g.p i ∉ D.pins .back :=
  awayB t (Nat.zero_lt_of_lt i.isLt) g.clear (emptyOK (i:=i))

theorem backFixed (t : Tight D) (hn : 0<n) {s x} (live : M.live s x)
    (ok : Enabled e s .back) : D.dir x .back=g.a := by
  have read:=pin D .back (D.step live ok) (by
    rw [(D.right live _).mpr ok]
    have l : D.gate .back (M.update x .back)=false := by
      simpa [Enabled,next,free] using D.right (M.move live ok) .back
    rw [l];decide)
  let i : Fin n:=⟨0,hn⟩
  cases ei : e i with
  | false =>
    have k : s.got i=false := by
      cases hi : s.got i with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (ei.symm.trans (M.valid live i ok hi)))
    have touch:=pin D (.input i) (D.step live ok) (by
      have no : D.gate (.input i) x=false := by
        simpa [Enabled,show s.busy=true from ok,ei] using D.right live (.input i)
      rw [no,(D.right (M.move live ok) _).mpr (show Enabled e (next s .back) (.input i) from
        ⟨k,Or.inl rfl⟩)];decide)
    exact (latePins g ⟨t.good i,ei⟩ _ touch).resolve_right (fun eq => notBack g t i (eq ▸ read))
  | true =>
    have same : D.gate (.input i) x = D.gate (.input i) (M.update x .back) := by
      rw [Bool.eq_iff_iff,D.right live,D.right (M.move live ok)]
      simp [Enabled,next,ei,free]
    exact (backPins g hn t.sb _ read).resolve_right
      (fun eq => changed D _ ((byLast D i).earlyXor ei (t.good i))
        (D.step live ok) same (eq.symm ▸ g.ri ei))

theorem postFixed (t : Tight D) (hn : 0<n) {s x} (live : M.live s x)
    (ok : Enabled e s .post) : D.dir x .post=g.r := by
  have eq : s=full := by
    have eqg:=funext ok.1
    have eqb:=ok.2
    cases s; exact State.mk.injEq _ _ _ _ |>.mpr ⟨eqg,eqb⟩
  subst s
  let z : Gap D:=⟨x,live⟩
  have a : z.a=g.a := backFixed g t hn z.latched rfl
  exact (backPins g hn t.sb _ z.rb).resolve_left (fun eq => z.ra hn (eq.trans a.symm))

def location : A n → Fin m
  | .input i => g.p i
  | .post => g.r
  | .back => g.a

theorem locInj (t : Tight D) (hn : 0<n) : Function.Injective (location g) := by
  have nr : ∀ i, g.p i≠g.r := fun i eq => notBack g t i (eq.symm ▸ g.rb)
  intro a b eq
  cases a <;> cases b <;> simp only [location] at eq <;> try rfl
  · exact congrArg Act.input (g.pp eq)
  all_goals first
    | exact False.elim (nr _ eq)
    | exact False.elim (nr _ eq.symm)
    | exact False.elim (g.ap _ eq)
    | exact False.elim (g.ap _ eq.symm)
    | exact False.elim (g.ra hn eq)
    | exact False.elim (g.ra hn eq.symm)

theorem individual (t : Tight D) (hn : 0<n) {s x a} (live : M.live s x)
    (ok : Enabled e s a) : D.dir x a=location g a := by
  cases a with
  | input i => exact inputFixed g t live ok
  | back => exact backFixed g t hn live ok
  | post => exact postFixed g t hn live ok

/-- Main identification of the physical writers. The allowance table,
    interpreted as a Boolean support, was the only quantity minimized. -/
theorem recoverWriters (D : Device e M) (hn : 0<n) (min : bill D ≤ minimum e) :
    ∃ putBit : A n → Fin m, Function.Injective putBit ∧
      ∀ s x a, M.live s x → Enabled e s a → M.update x a=flip (putBit a) x := by
  let z:=(byLast D ⟨0,hn⟩).gap
  have t:=(budget D hn).2 min
  refine ⟨location z,locInj z t hn,?_⟩
  intro s x a live ok
  rw [D.step live ok,individual z t hn live ok]

end WM.Read
#print axioms WM.Read.locInj
#print axioms WM.Read.recoverWriters
