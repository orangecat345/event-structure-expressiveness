import Read
namespace WM.Read
open Cube
variable {n m : Nat} {e : Word n} {M : Machine e (Word m)}
variable {D : Device e M} {i j : Fin n}

structure Gap (D : Device e M) where
  u : Word m
  top : M.live full u

theorem postOK : Enabled e full .post := by simp [Enabled,full,free]
theorem emptyOK : Enabled e empty (.input i) := ⟨rfl,Or.inl rfl⟩

namespace Gap
variable (g : Gap D)

def b := M.update g.u .post
def h := M.update g.b .back
def first (i : Fin n) := M.update g.h (.input i)
def r := D.dir g.u .post
def a := D.dir g.b .back
def p (i : Fin n) := D.dir g.h (.input i)
theorem latched : M.live wait0 g.b := M.move g.top postOK
theorem clear : M.live empty g.h := M.move (a:=.back) g.latched rfl
theorem took (i : Fin n) : M.live (next empty (.input i)) (g.first i) := M.move g.clear emptyOK
theorem ub : g.b = flip g.r g.u := D.step g.top postOK
theorem bh : g.h = flip g.a g.b := D.step (j:=.back) g.latched rfl
theorem hi (i : Fin n) : g.first i = flip (g.p i) g.h := D.step g.clear emptyOK

theorem ra (hn : 0<n) : g.r ≠ g.a := by
  intro eq
  have l := g.clear
  rw [g.bh,g.ub,eq,twice] at l
  have bad:=congrFun (congrArg State.got (M.unique g.top l)) ⟨0,hn⟩
  contradiction

theorem ap (i : Fin n) : g.a ≠ g.p i := by
  intro eq
  have l := g.took i
  rw [g.hi,g.bh,eq,twice] at l
  have bad:=congrArg State.busy (M.unique g.latched l)
  contradiction

theorem pp : Function.Injective g.p := by
  intro i j eq
  have l := g.took i
  rw [g.hi,eq,←g.hi] at l
  have same:=congrFun (congrArg State.got (M.unique l (g.took j))) i
  simpa [next,put,empty,free] using same

theorem ui (i : Fin n) : D.gate (.input i) g.u = false := by
  simpa [Enabled,full,free] using D.right g.top (.input i)

theorem bi (i : Fin n) : D.gate (.input i) g.b = e i := by
  simpa [Enabled,wait0] using D.right g.latched (.input i)

theorem he (i : Fin n) : D.gate (.input i) g.h = true := (D.right g.clear _).mpr emptyOK
theorem fi (i : Fin n) : D.gate (.input i) (g.first i) = false := by
  simpa [Enabled,next,put] using D.right (g.took i) (.input i)
theorem fj (ne : i ≠ j) : D.gate (.input i) (g.first j) = true :=
  (D.right (g.took j) _).mpr (by simp [Enabled,next,put,ne,empty,free])
theorem ubk : D.gate .back g.u = false := by
  simpa [Enabled,full,free] using D.right g.top .back
theorem bbk : D.gate .back g.b = true := (D.right g.latched _).mpr rfl
theorem hbk : D.gate .back g.h = false := by
  simpa [Enabled,empty,free] using D.right g.clear .back
theorem ibk (i : Fin n) : D.gate .back (g.first i) = false := by
  simpa [Enabled,next,empty,free] using D.right (g.took i) .back
theorem uf : D.gate .post g.u = true := (D.right g.top _).mpr postOK
theorem bf : D.gate .post g.b = false := by
  simpa [Enabled,wait0] using D.right g.latched .post
theorem rf : g.r ∈ D.pins .post := pin D _ g.ub (by rw [g.uf,g.bf];decide)
theorem rb : g.r ∈ D.pins .back := pin D _ g.ub (by rw [g.ubk,g.bbk];decide)
theorem ab : g.a ∈ D.pins .back := pin D _ g.bh (by rw [g.bbk,g.hbk];decide)
theorem pi (i : Fin n) : g.p i ∈ D.pins (.input i) :=
  pin D _ (g.hi i) (by rw [g.he,g.fi];decide)
theorem ai (l : e i = false) : g.a ∈ D.pins (.input i) :=
  pin D _ g.bh (by rw [g.bi,g.he,l];decide)
theorem ri (ear : e i = true) : g.r ∈ D.pins (.input i) :=
  pin D _ g.ub (by rw [g.bi,g.ui,ear];decide)
include g
theorem twoB (hn : 0<n) : 2 ≤ (D.pins .back).length := two g.rb g.ab (g.ra hn)
theorem twoL (l : e i = false) : 2 ≤ (D.pins (.input i)).length :=
  two (g.ai l) (g.pi i) (g.ap i)
theorem zerosB (hn : 0<n) (t : Tiny D .back) : Across D .back false :=
  twoEdges D _ t g.ub g.bh (g.ra hn) g.ubk (by rw [g.bbk];decide) g.hbk
theorem zerosL (l : e i=false) (t : Tiny D (.input i)) : Across D (.input i) false :=
  twoEdges D _ t g.bh (g.hi i) (g.ap i) ((g.bi i).trans l) (by rw [g.he];decide) (g.fi _)

theorem zerosE (ear : e i=true) (t : Tiny D (.input i)) : Across D (.input i) false := by
  have ok : Enabled e wait0 (.input i) := ⟨rfl,Or.inr ear⟩
  have l:=M.move g.latched ok
  have off : D.gate (.input i) (M.update g.b (.input i))=false := by
    simpa [Enabled,next,put] using D.right l (.input i)
  have diff : g.r ≠ D.dir g.b (.input i) := by
    intro eq
    rw [D.step g.latched ok,←eq,g.ub,twice] at l
    have bad:=congrArg State.busy (M.unique g.top l)
    contradiction
  exact twoEdges D _ t g.ub (D.step g.latched ok) diff (g.ui _) (by rw [g.bi,ear];decide) off
end Gap

def penult (i : Fin n) : State (Fin n) := free (fun j => decide (j≠i))
structure Last (D : Device e M) (i : Fin n) where
  v : Word m
  before : M.live (penult i) v

namespace Last
variable (t : Last D i)

theorem ready : Enabled e (penult i) (.input i) := by simp [Enabled,penult,free]

def gap : Gap D where
  u := M.update t.v (.input i)
  top := by
    have eq : next (penult i) (.input i)=full := by
      simp [next,penult,full,free]
      funext j
      by_cases h : j=i <;> simp [put,h]
    rw [←eq]
    exact M.move t.before ready

def w := D.dir t.v (.input i)
theorem vu : t.gap.u = flip t.w t.v := D.step t.before ready
theorem wr : t.w ≠ t.gap.r := by
  intro eq
  have l:=t.gap.latched
  rw [t.gap.ub,t.vu,eq,twice] at l
  have bad:=congrArg State.busy (M.unique t.before l)
  contradiction

theorem vi : D.gate (.input i) t.v = true := (D.right t.before _).mpr ready
theorem vj (ne : j ≠ i) : D.gate (.input j) t.v = false := by
  simpa [Enabled,penult,free,ne] using D.right t.before (.input j)
theorem vf : D.gate .post t.v = false := by
  have hn : ¬Enabled e (penult i) .post := fun k => by simpa [penult,free] using k.1 i
  simpa [hn] using D.right t.before .post
theorem wi : t.w ∈ D.pins (.input i) := pin D _ t.vu (by rw [t.vi,t.gap.ui];decide)
theorem wf : t.w ∈ D.pins .post := pin D _ t.vu (by rw [t.vf,t.gap.uf];decide)
include t
theorem twoF : 2 ≤ (D.pins .post).length := two t.wf t.gap.rf t.wr
theorem twoE (ear : e i=true) : 2 ≤ (D.pins (.input i)).length :=
  two t.wi (t.gap.ri ear) t.wr
theorem allE (ear : e i=true) (sz : Tiny D (.input i)) :
    D.pins (.input i) ⊆ D.pins .post := by
  intro c hc
  rcases pair D _ sz t.wi (t.gap.ri ear) t.wr c hc with rfl|rfl
  · exact t.wf
  · exact t.gap.rf

theorem earlyXor (ear : e i=true) (sz : Tiny D (.input i)) :
    Sensitive D (.input i) :=
  linear D _ sz (t.gap.zerosE ear sz)
    (twoEdges D _ sz t.vu t.gap.ub t.wr t.vi (by rw [t.gap.ui]; decide) ((t.gap.bi _).trans ear))
end Last

noncomputable def byLast (D : Device e M) (i : Fin n) : Last D i :=
  let h:=M.anyFree (List.finRange n) List.mem_finRange (penult i).got
  ⟨h.choose,h.choose_spec⟩

theorem twoI (D : Device e M) (i : Fin n) : 2 ≤ (D.pins (.input i)).length := by
  cases v : e i with
  | false => exact (byLast D i).gap.twoL v
  | true => exact (byLast D i).twoE v

end WM.Read
#print axioms WM.Read.twoI
#print axioms WM.Read.Gap.twoB
#print axioms WM.Read.Last.earlyXor
