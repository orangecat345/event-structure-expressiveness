import Fan
import TapCut
namespace WM.Returns
open scoped Classical
open WM.Lag WM.Lag.Net
variable {J B : Type} [DecidableEq J] [DecidableEq B] (D : B → J → Bool)

variable (l : List (Ev J B)) (al : ∀ a, a ∈ l)
    (pos : ∀ b, ∃ i, D b i=true)

include pos in
theorem realPost (b : B) :
    Slice.current (fun i => !(D b i)) (graph D l al) (port b) .post := by
  apply (Slice.ready_now _ _ _ (inject b) (localTable D l al b) _).mpr
  intro a c
  obtain ⟨i,rfl⟩:=(post D l al pos a).mp c
  exact ⟨.input i,rfl⟩

theorem realBack (b : B) :
    Slice.current (fun i => !(D b i)) (graph D l al) (port b) .back := by
  apply (Slice.ready_now _ _ _ (inject b) (localTable D l al b) _).mpr
  intro a c
  rw [(back D l al b a).mp c]
  exact ⟨.post,rfl⟩

include pos in
/-- Every projection is an actual WaitMerge, and the product synchronizing
    registration and release guards recovers all permissions. -/
theorem sync (b₀ : B) {x : Counts (Ev J B)} (p : (graph D l al).Walk (fun _=>0) x)
    (a : Ev J B) :
    (graph D l al).ready x a ↔
      ∀ (b : B) (v : Act J), port b v=a →
        WM.Enabled (fun i=> !(D b i)) (Slice.unpack (x ∘ port b)) v := by
  have ok:=(graph D l al).walk_valid p (fun i j=>by simpa using (graph D l al).pos i j)
  have proj (b : B) := Slice.projected_perm _ _ _ (localTable D l al b) (inject b) ok
  constructor
  · intro r b v eq
    apply (proj b v).mp
    rw [eq]
    exact fun _ _=>r _
  intro t
  cases a with
  | post => exact (realPost D l al pos b₀ x p).mp (t b₀ .post rfl)
  | back b => exact (realBack D l al b x p).mp (t b .back rfl)
  | input i =>
    rw [(graph D l al).reduced ok]
    intro a c
    have nr:=c.1
    rcases (input D l al i a).mp c with ⟨rfl,_⟩|⟨b,rfl,_⟩
    · exact (proj b₀ (.input i)).mpr (t b₀ (.input i) rfl) _ ⟨.post,rfl⟩ nr
    · exact (proj b (.input i)).mpr (t b (.input i) rfl) _ ⟨.back,rfl⟩ nr

def watching (s : List J) : Ev J B → Prop
  | .post => True
  | .input i => i∈s
  | .back _ => False

omit [DecidableEq J] [DecidableEq B] in
theorem sees {s : List J} {k : Ev J B} (x : watching s k) (ne : k≠.post) :
    ∃ i, i∈s ∧ k=.input i := by
  cases k <;> simp_all [watching]

theorem missing_input (s : List J) (i : J) :
    (graph D l al).miss (watching s) .post (.input i) ↔ i∉s := by
  constructor
  · intro h g
    exact (graph D l al).miss_hidden h g
  · refine fun g=>⟨by simp,?_⟩
    intro k vis ne
    obtain ⟨u,h,rfl⟩:=sees vis ne
    have a : i≠u:=fun t=>g (t.symm ▸ h)
    simp [via,graph,dist,a]

theorem missing_back (s : List J) (b : B) :
    (graph D l al).miss (watching s) .post (.back b) ↔ Taps.absent s (D b)=true := by
  simp only [Taps.absent,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h i a
    have w:=h.2 (.input i) a (by simp)
    simp [via,graph,dist] at w
    grind
  · refine fun g=>⟨by simp,?_⟩
    intro k vis ne
    obtain ⟨u,h,rfl⟩:=sees vis ne
    simp [via,graph,dist,g u h]

end WM.Returns
#print axioms WM.Returns.realPost
#print axioms WM.Returns.realBack
#print axioms WM.Returns.sync
#print axioms WM.Returns.missing_input
#print axioms WM.Returns.missing_back

