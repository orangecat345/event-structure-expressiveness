import ReadLocal
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

abbrev Good (D : Device e M) (i : Fin n) := Tiny D (.input i)
def IsLate (D : Device e M) (i : Fin n) := Good D i ∧ e i=false
def IsEarly (D : Device e M) (i : Fin n) := Good D i ∧ e i=true

variable (g : Gap D) (t : Last D i) (v : Last D j)

theorem apartEarly (l : IsEarly D i) (ne : i≠j) : v.w ∉ D.pins (.input i) :=
  changed D _ ((byLast D i).earlyXor l.2 l.1) v.vu (by rw [v.vj ne,v.gap.ui])

theorem latePins (l : IsLate D i) : ∀ c ∈ D.pins (.input i), c=g.a ∨ c=g.p i :=
  pair D _ l.1 (g.ai l.2) (g.pi i) (g.ap i)

theorem backPins (hn : 0<n) (sb : Tiny D .back) :
    ∀ c ∈ D.pins .back, c=g.a ∨ c=g.r :=
  pair D _ sb g.ab g.rb (g.ra hn).symm

/-- Comparing two late permissions forces all returns to use a common pin. -/
theorem agreeA (l : IsLate D i) (k : IsLate D j) (ne : i≠j) (z : Gap D) :
    z.a=g.a := by
  rcases latePins g l _ (z.ai l.2) with h|h
  · exact h
  rcases latePins g k _ (z.ai k.2) with h'|h'
  · exact h'
  exact False.elim (ne (g.pp (h.symm.trans h')))

include g t in
theorem diagLate (l : IsLate D i) (a : t.gap.a=g.a) (w : t.w=g.p i) :
    Sensitive D (.input i) := by
  have nr : t.gap.r ∉ D.pins (.input i) := by
    intro h
    rcases latePins g l _ h with e'|e'
    · exact t.gap.ra (Nat.zero_lt_of_lt i.isLt) (e'.trans a.symm)
    · exact t.wr (w.trans e'.symm)
  have wt : t.w ≠ t.gap.a := by rw [w,a];exact (g.ap i).symm
  apply linear D _ l.1 (g.zerosL l.2 l.1)
  refine ⟨t.v,t.gap.h,t.vi,t.gap.he _,?_⟩
  intro c hc
  have nc : c≠t.gap.r := fun q => nr (q ▸ hc)
  rw [t.gap.bh]
  by_cases d : c=t.gap.a
  · rw [d,atI,t.gap.ub,away (t.gap.ra (Nat.zero_lt_of_lt i.isLt)).symm,t.vu,away wt.symm]
    simp
  · rw [away d,t.gap.ub,away nc,t.vu]
    have eq := (latePins g l _ hc).resolve_left (fun h => d (h.trans a.symm))
    rw [eq,←w,atI]
    simp

/- A late return line cannot also be its own mirrored post direction
    if both tests have size two. -/
include t in
theorem lateNotR (l : IsLate D i) (sb : Tiny D .back) : g.r≠g.p i := by
  have hn := Nat.zero_lt_of_lt i.isLt
  intro eq
  have rp : t.gap.r ∈ D.pins (.input i) := by
    rcases backPins g hn sb _ t.gap.rb with h|h
    · rw [h];exact g.ai l.2
    · rw [h,eq];exact g.pi _
  have aw : t.gap.a=t.w :=
    (pair D _ l.1 t.wi rp t.wr _ (t.gap.ai l.2)).resolve_right (t.gap.ra hn).symm
  have yh : t.gap.h=flip t.gap.r t.v := by
    rw [t.gap.bh,t.gap.ub,t.vu,aw,commute t.w t.gap.r,twice]
  have bad := adjacent D _ l.1 (g.zerosL l.2 l.1) rp yh (by rw [t.vi];decide)
  rw [t.gap.he] at bad
  contradiction

theorem fixedA (l : IsLate D i) (sb : Tiny D .back) (z : Gap D) : z.a=g.a := by
  have n := lateNotR g (byLast D i) l sb
  have hn := Nat.zero_lt_of_lt i.isLt
  rcases backPins g hn sb _ z.ab with v|v
  · exact v
  rcases latePins g l _ (z.ai l.2) with h|h
  · exact h
  · exact False.elim (n (v.symm.trans h))

theorem fixedR (l : IsLate D i) (sb : Tiny D .back) (z : Gap D) : z.r=g.r :=
  let hn := Nat.zero_lt_of_lt i.isLt
  (backPins g hn sb _ z.rb).resolve_left (fun h => z.ra hn (h.trans (fixedA g l sb z).symm))

/- When the last input takes the shared return line, the following
    post must update the private position of *every other* late binary test. -/
include t in
theorem shared (k : IsLate D j) (ne : j≠i) (a : t.gap.a=g.a) (w : t.w=g.a) :
    t.gap.r=g.p j := by
  have rp : t.gap.r ∈ D.pins (.input j) := by
    apply pin D _ (u:=t.v) (v:=t.gap.h)
    · rw [t.gap.bh,t.gap.ub,t.vu,w,a,commute g.a t.gap.r,twice]
    · rw [t.vj ne,t.gap.he];decide
  exact (latePins g k _ rp).resolve_left
    (fun h => t.gap.ra (Nat.zero_lt_of_lt i.isLt) (h.trans a.symm))

theorem exclusive (l : IsLate D i) (sb : Tiny D .back) (ne : i≠j) : t.w≠v.w := by
  intro eq
  rcases latePins t.gap l _ t.wi with h|h
  · have r:=shared t.gap v l ne (fixedA t.gap l sb v.gap) (eq.symm.trans h)
    exact lateNotR t.gap t l sb ((fixedR t.gap l sb v.gap).symm.trans r)
  · exact changed D _ (diagLate t.gap t l rfl h) v.vu
      (by rw [v.vj ne,v.gap.ui]) (eq ▸ t.wi)

include g t in
theorem forcePrivate (l : IsLate D i) (k : IsLate D j) (ne : i≠j) (sb : Tiny D .back) :
    t.w=g.p i :=
  (latePins g l _ t.wi).resolve_left (fun h =>
    lateNotR g (byLast D j) k sb ((fixedR g l sb t.gap).symm.trans
      (shared g t k ne.symm (fixedA g l sb t.gap) h)))

end WM.Read
#print axioms WM.Read.lateNotR
#print axioms WM.Read.forcePrivate
#print axioms WM.Read.exclusive
