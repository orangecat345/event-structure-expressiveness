import Std
namespace Spectrum.History.Counter

namespace Symmetry
variable {G : Type}
def d₁ (op : G → G → G) (s b : G → Int) (g h : G) : Int :=
  b g + s g * b h - b (op g h)
def d₂ (op : G → G → G) (s : G → Int) (c : G → G → Int) (g h k : G) : Int :=
  s g * c h k - c (op g h) k + c g (op h k) - c g h

theorem complex (op : G → G → G) (s b : G → Int)
    (assoc : ∀ g h k, op (op g h) k = op g (op h k))
    (mult : ∀ g h, s (op g h) = s g * s h) (g h k : G) :
    d₂ op s (d₁ op s b) g h k = 0 := by
  simp only [d₁, d₂, assoc, mult]
  grind

theorem lift_cocycle (op : G → G → G) (s b : G → Int) (c : G → G → Int)
    (assoc : ∀ g h k, op (op g h) k = op g (op h k))
    (mult : ∀ g h, s (op g h) = s g * s h)
    (lift : ∀ g h, d₁ op s b g h = 3 * c g h) (g h k : G) :
    d₂ op s c g h k = 0 := by
  have z := complex op s b assoc mult g h k
  simp only [d₂, lift] at z
  unfold d₂
  grind

theorem fixed_trivializes (op : G → G → G) (s b : G → Int) (c : G → G → Int)
    (mult : ∀ g h, s (op g h) = s g * s h)
    (lift : ∀ g h, d₁ op s b g h = 3 * c g h) (v : Int) (u : G → Int)
    (fixed : ∀ g, b g + (s g - 1) * v = 3 * u g) (g h : G) :
    d₁ op s u g h = c g h := by
  have h₁ := fixed g
  have h₂ := fixed h
  have h₃ := fixed (op g h)
  have h₄ := lift g h
  simp only [d₁, mult] at h₁ h₂ h₃ h₄ ⊢
  grind

theorem lift_same (op : G → G → G) (s b a : G → Int)
    (c e : G → G → Int)
    (ha : ∀ g h, d₁ op s (fun i => b i + 3 * a i) g h = 3 * e g h)
    (hb : ∀ g h, d₁ op s b g h = 3 * c g h) (g h : G) :
    e g h - c g h = d₁ op s a g h := by
  have x := ha g h
  have y := hb g h
  simp only [d₁] at x y ⊢
  grind

theorem circle_sum (op : G → G → G) (s b : G → Int)
    (one r rr : G) (h₀ : op one r = r) (h₁ : op r r = rr) (h₂ : op rr r = one)
    (k₀ : s one = 1) (k₁ : s r = 1) (k₂ : s rr = 1) :
    d₁ op s b one r + d₁ op s b r r + d₁ op s b rr r = 3 * b r := by
  simp only [d₁, h₀, h₁, h₂, k₀, k₁, k₂]
  omega

/-- A multiple of the integral lift is a boundary only if its
    multiplier kills the translation at the order-three element. -/
theorem detects (op : G → G → G) (s b : G → Int) (c : G → G → Int)
    (lift : ∀ g h, d₁ op s b g h = 3 * c g h)
    (one r rr : G) (h₀ : op one r = r) (h₁ : op r r = rr) (h₂ : op rr r = one)
    (k₀ : s one = 1) (k₁ : s r = 1) (k₂ : s rr = 1)
    (m : Int) (a : G → Int) (bound : ∀ g h, d₁ op s a g h = m * c g h) :
    m * b r = 3 * a r := by
  have x := circle_sum op s b one r rr h₀ h₁ h₂ k₀ k₁ k₂
  have y := circle_sum op s a one r rr h₀ h₁ h₂ k₀ k₁ k₂
  simp only [lift] at x
  simp only [bound] at y
  grind

theorem rotation_nonzero (m b a : Int) (h : b=1 ∨ b=2) (p : m*b=3*a) :
    m%3 = 0 := by
  rcases h with rfl|rfl <;> omega

theorem kills_flips (e k : G) (b : G → Int) (s : G → Int) (op : G → G → G)
    (ee : op e e=e) (kk : op k k=e) (se : s e=1) (sk : s k=1)
    (z : ∀ g h, d₁ op s b g h % 3 = 0) : b k % 3 = 0 := by
  have a := z e e
  have c := z k k
  simp only [d₁,ee,kk,se,sk] at a c
  omega

theorem descends (op : G → G → G) (s b : G → Int) (g k : G)
    (a : b k % 3 = 0) (z : d₁ op s b g k % 3 = 0) :
    b (op g k) % 3 = b g % 3 := by
  have h : s g * b k % 3 = 0 := by
    rw [Int.mul_emod, a]
    simp
  unfold d₁ at z
  omega

end Symmetry
end Spectrum.History.Counter
#print axioms Spectrum.History.Counter.Symmetry.complex
#print axioms Spectrum.History.Counter.Symmetry.lift_cocycle
#print axioms Spectrum.History.Counter.Symmetry.fixed_trivializes
#print axioms Spectrum.History.Counter.Symmetry.lift_same
#print axioms Spectrum.History.Counter.Symmetry.circle_sum
#print axioms Spectrum.History.Counter.Symmetry.detects
#print axioms Spectrum.History.Counter.Symmetry.rotation_nonzero
#print axioms Spectrum.History.Counter.Symmetry.kills_flips
#print axioms Spectrum.History.Counter.Symmetry.descends
