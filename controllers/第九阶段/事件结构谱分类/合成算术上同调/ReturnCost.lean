import Std
namespace Spectrum.History.Counter

namespace ReturnCost
set_option maxHeartbeats 500000
variable {A I B S : Type}

def blocked (L : A → I → Prop) (X : A → Prop) (i : I) : Prop :=
  ∃ a, X a ∧ L a i

def drop (X C : A → Prop) (a : A) : Prop := X a ∧ ¬ C a

def compatible (L : A → I → Prop) (X Y : A → Prop) : Prop :=
  ∀ C : A → Prop, (∀ a, C a → X a ∧ Y a) →
    ∀ i, blocked L (drop X C) i ↔ blocked L (drop Y C) i

private theorem shrink {L : A → I → Prop} {X Y C : A → Prop} {i : I}
    (h : blocked L (drop X Y) i → blocked L (drop Y X) i)
    (sub : ∀ a, C a → X a) :
    blocked L (drop X C) i → blocked L (drop Y C) i := by
  rintro ⟨a, ⟨hx,hc⟩,ha⟩
  by_cases hy : Y a
  · exact ⟨a,⟨hy,hc⟩,ha⟩
  obtain ⟨b,⟨hb,nb⟩,ht⟩ := h ⟨a,⟨hx,hy⟩,ha⟩
  exact ⟨b,⟨hb,fun c => nb (sub b c)⟩,ht⟩

/-- Remove all common pending identities. This one suffix tests all common suffixes. -/
theorem common_suffix (L : A → I → Prop) (X Y : A → Prop) :
    compatible L X Y ↔ ∀ i, blocked L (drop X Y) i ↔ blocked L (drop Y X) i := by
  constructor
  · intro h i
    specialize h (fun a => X a ∧ Y a) (fun _ ht => ht) i
    simp only [blocked,drop] at *
    constructor
    · rintro ⟨a,⟨hx,hy⟩,ha⟩
      obtain ⟨b,⟨by',hn⟩,hb⟩ := h.mp ⟨a,⟨hx,fun q => hy q.2⟩,ha⟩
      exact ⟨b,⟨by',fun bx => hn ⟨bx,by'⟩⟩,hb⟩
    · rintro ⟨a,⟨hy,hx⟩,ha⟩
      obtain ⟨b,⟨bx,hn⟩,hb⟩ := h.mpr ⟨a,⟨hy,fun q => hx q.1⟩,ha⟩
      exact ⟨b,⟨bx,fun by' => hn ⟨bx,by'⟩⟩,hb⟩
  · intro h C sub i
    exact ⟨shrink (h i).mp (fun a ha => (sub a ha).1),
           shrink (h i).mpr (fun a ha => (sub a ha).2)⟩

/-- A fixed continuation completing the first component distinguishes all chosen tags
    of the other component, simultaneously in every slice. -/
theorem tag_separation (code : A → B → S) (finish : A → S → S) (last : B → S)
    (complete : ∀ a b, finish a (code a b) = last b)
    (sep : ∀ b c, last b = last c → b = c)
    (a : A) (b c : B) (eq : code a b = code a c) : b = c := by
  apply sep
  rw [← complete a b, ← complete a c, eq]

/-- If two joint codes have the same image under a common return and both
    have a predecessor in the same slice, they were already the same code. -/
theorem no_double_use (code : A → B → S) (step : S → S) (x y : A)
    (move : ∀ b, step (code x b) = code y b)
    (sep : ∀ b c, code y b = code y c → b = c)
    (b c : B) (eq : step (code x b) = step (code x c)) :
    code x b = code x c := by
  have e := sep b c (by rw [← move, ← move, eq])
  rw [e]

/-- One chart supplies a list of code classes. Elements are abstract, so the
    same argument includes chart averaging and changes of the survivor. -/
def total (f : A → Int) (xs : List A) : Int := (xs.map f).sum

theorem same_total (f : A → Int) {xs ys : List A} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  | swap => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

inductive Assemble (merge : A → A → A → Prop) : List A → List A → Prop where
  | perm {xs ys} (p : xs.Perm ys) : Assemble merge xs ys
  | join {x y z xs} (h : merge x y z) : Assemble merge (x::y::xs) (z::xs)
  | more {x xs} : Assemble merge xs (x::xs)
  | trans {xs ys zs} (h : Assemble merge xs ys) (g : Assemble merge ys zs) :
      Assemble merge xs zs

theorem coarsen {merge : A → A → A → Prop} (f : A → Int) (nn : ∀ a, 0 ≤ f a)
    (super : ∀ a b c, merge a b c → f a + f b ≤ f c)
    {xs ys : List A} (h : Assemble merge xs ys) : total f xs ≤ total f ys := by
  induction h with
  | perm p => exact Int.le_of_eq (same_total f p)
  | @join x y z t e =>
    have := super x y z e
    simp only [total,List.map_cons,List.sum_cons]
    omega
  | @more x t =>
    have := nn x
    simp only [total,List.map_cons,List.sum_cons]
    omega
  | trans _ _ ih ij => exact Int.le_trans ih ij

theorem class_sum (w before after : A → Int) (xs : List A)
    (bound : ∀ x ∈ xs, w x + after x - before x ≤ 8) :
    total w xs + total after xs - total before xs ≤ 8 * (xs.length : Int) := by
  induction xs with
  | nil => simp [total]
  | cons x t ih =>
    have hx := bound x (by simp)
    have ht := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem product_price (w before after : A → Int) (xs : List A) (r : Int)
    (cover : total w xs = 348 * r)
    (shift : total before xs ≤ total after xs)
    (bound : ∀ x ∈ xs, w x + after x - before x ≤ 8) :
    87 * r ≤ 2 * (xs.length : Int) := by
  have := class_sum w before after xs bound
  omega

theorem rate_gap : 2*86^59 > (87:Nat)^59 ∧ 2*86^60 < (87:Nat)^60 := by decide
theorem seven_cut :
    2^37 < 43*(41:Nat)^6 ∧ 43^7 ≤ (2:Nat)^38 ∧
    2^38 * 2^6 < 45*(87:Nat)^6 ∧ 45^7 ≤ (2:Nat)^39 := by decide

end ReturnCost
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.ReturnCost.common_suffix
#print axioms Spectrum.History.Counter.ReturnCost.tag_separation
#print axioms Spectrum.History.Counter.ReturnCost.no_double_use
#print axioms Spectrum.History.Counter.ReturnCost.same_total
#print axioms Spectrum.History.Counter.ReturnCost.coarsen
#print axioms Spectrum.History.Counter.ReturnCost.class_sum
#print axioms Spectrum.History.Counter.ReturnCost.product_price
#print axioms Spectrum.History.Counter.ReturnCost.rate_gap
#print axioms Spectrum.History.Counter.ReturnCost.seven_cut
