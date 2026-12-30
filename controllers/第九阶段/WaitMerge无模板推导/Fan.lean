import Late
namespace WM.Returns
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J B : Type} [DecidableEq J] [DecidableEq B] (D : B → J → Bool)

inductive Ev (J B : Type) where
  | input (i : J)
  | post
  | back (b : B)
  deriving DecidableEq

def dist : Ev J B → Ev J B → Int
  | .input i, .input k => if i=k then 0 else 1
  | .post, .input _ => 1
  | .back b, .input k => if D b k then 1 else 2
  | .back b, .back c => if b=c then 0 else 1
  | .back _, .post => 1
  | _,_ => 0

set_option maxHeartbeats 1000000 in
theorem tri (a b c : Ev J B) : dist D a c ≤ dist D a b+dist D b c := by
  cases a <;> cases b <;> cases c <;> simp [dist] <;> grind

def graph (l : List (Ev J B)) (all' : ∀ a, a ∈ l) : Net (Ev J B) where
  names:=l
  all:=all'
  d:=dist D
  zero:=by intro i;cases i <;> simp [dist]
  pos:=by intro i j; cases i <;> cases j <;> simp [dist] <;> grind
  tri:=tri D
  live:=by intro i j ne; cases i <;> cases j <;> simp_all [dist] <;> grind

def port (b : B) : Act J → Ev J B
  | .input i => .input i
  | .post => .post
  | .back => .back b

omit [DecidableEq J] [DecidableEq B] in
theorem inject (b : B) : Function.Injective (port b (J:=J)) := by
  intro i j eq
  cases i <;> cases j <;> simp [port] at * <;> simp_all

variable (l : List (Ev J B)) (all' : ∀ a, a ∈ l)
    (nonempty : ∀ b, ∃ i, D b i=true)

theorem localTable (b : B) :
    Slice.fits (fun i => !(D b i)) (graph D l all') (port b) := by
  intro i j
  cases i <;> cases j <;> simp [graph,port,dist,Slice.contract] <;> grind

include nonempty in
theorem post (a : Ev J B) :
    (graph D l all').cover a .post ↔ ∃ i, a=.input i := by
  cases a with
  | post => simp [cover]
  | input i =>
    refine ⟨fun _ => ⟨i,rfl⟩,fun _=>⟨by simp,?_⟩⟩
    intro k g u
    cases k <;> simp_all [graph,dist] <;> grind
  | back b =>
    obtain ⟨i,t⟩:=nonempty b
    refine ⟨fun c=>?_,by simp⟩
    have z:=c.2 (.input i) (by simp) (by simp)
    simp [graph,dist,t] at z

theorem back (b : B) (a : Ev J B) :
    (graph D l all').cover a (.back b) ↔ a=.post := by
  constructor
  · intro c
    apply Classical.byContradiction
    intro ne
    have r:=c.2 .post (Ne.symm ne) (by simp)
    have t:=c.1
    cases a <;> simp_all [graph,dist]
  · rintro rfl
    refine ⟨by simp,?_⟩
    intro k a c
    cases k <;> simp_all [graph,dist]

theorem input (i : J) (a : Ev J B) :
    (graph D l all').cover a (.input i) ↔
      (a=.post ∧ ∀ b, D b i=false) ∨ ∃ b, a=.back b ∧ D b i=true := by
  cases a with
  | input k =>
    refine ⟨fun c=>?_,by simp⟩
    have z:=c.2 .post (by simp) (by simp)
    have t:=c.1
    simp [graph,dist] at z
    grind
  | post =>
    simp
    constructor
    · intro c b
      have z:=c.2 (.back b) (by simp) (by simp)
      simp [graph,dist] at z
      grind
    · intro h
      refine ⟨by simp,?_⟩
      intro k g u
      cases k <;> simp_all [graph,dist] <;> grind
  | back b =>
    simp
    constructor
    · intro c
      have z:=c.2 .post (by simp) (by simp)
      simp [graph,dist] at z
      grind
    · intro h
      refine ⟨by simp,?_⟩
      intro k g u
      cases k <;> simp_all [graph,dist] <;> grind

end WM.Returns
#print axioms WM.Returns.tri
#print axioms WM.Returns.inject
#print axioms WM.Returns.localTable
#print axioms WM.Returns.post
#print axioms WM.Returns.back
#print axioms WM.Returns.input

