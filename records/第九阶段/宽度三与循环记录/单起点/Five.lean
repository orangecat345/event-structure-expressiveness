import Std

/- Arithmetic interface. Counts and clique certificates have to be supplied
by the combinatorial lemmas, not assumed to equal one another. -/
namespace FivePrice

def B (k p : Nat) := k + p
def M (k p : Nat) := k + 2*p

theorem estimates (k w e d u p q t s : Nat)
    (total : k = e+d+u) (outside : p ≤ u) (distinct : 2*p ≤ u+s)
    (mono : q ≤ t) (cliques : q+t+s ≤ w) :
    B e p + d ≤ k ∧ M e p + M d q ≤ B k w := by
  unfold B M
  omega

-- The rank/cost window used by the finite checker.  No computation on
-- three factors is needed outside this interval.
theorem window (k w e d f u p q t s : Nat)
    (small : M k w < 81)
    (total : k=e+d+u)
    (root : 4 ≤ p) (mono : p ≤ q) (further : q ≤ t)
    (bands : 2*t ≤ w) (ranks : q+t+s ≤ w)
    (base : 22 ≤ e+p) (priced : 9 ≤ d) (out1 : p ≤ u)
    (double : f+p ≤ 2*u+s)
    (silent : t ≤ 5 → 25 ≤ e ∧ 25 ≤ d ∧ 25 ≤ f) :
    12 ≤ w ∧ w ≤ 24 := by
  unfold M at small
  omega

theorem compression (a b c p f u s r h : Nat)
    (hp : a≤p) (hf : b≤f) (hs : s≤c)
    (one : p≤u) (two : f≤2*u)
    (strong : 2*p ≤ u+s) (twice : p+f ≤ 2*u+s)
    (hot : 3*r≤u) (energy : 9*r≤u+2*s) (zero : s=0 → h≤u) :
    a≤u ∧ b≤2*u ∧ 2*a ≤ u+c ∧ a+b ≤ 2*u+c ∧
    3*r ≤ u ∧ 9*r ≤ u+2*c ∧ (c=0 → h≤u) := by omega

theorem weak_pair (k p : Nat) (pk : 4 ≤ p) (k0 : 12 ≤ k)
    (k8 : p ≤ 8 → 14 ≤ k)
    (k7 : p ≤ 7 → 17 ≤ k)
    (k5 : p ≤ 5 → 25 ≤ k) :
    21 ≤ B k p ∧ (p ≤ 8 → 22 ≤ B k p) ∧ 29 ≤ M k p ∧
    (M k p = 29 → p=6 ∧ k=17) := by
  unfold B M
  omega

theorem mixed_pair (k p : Nat) (p0 : 6 ≤ p) (k0 : 11 ≤ k)
    (k8 : p ≤ 8 → 13 ≤ k)
    (k7 : p ≤ 7 → 15 ≤ k) :
    20 ≤ B k p ∧ 27 ≤ M k p := by
  unfold B M
  omega

-- A lower bound for every pair of distinct deleted indices.
theorem two_deletions (cost kD bE muEE muED : Nat)
    (first : bE+kD ≤ cost) (second : muEE+muED ≤ bE) :
    kD + muEE + muED ≤ cost := by omega

-- Use the price-81 upper set even when j has no outgoing arrow into S.
theorem nonempty (cost kD ee ed : Nat) (chain : kD+ee+ed ≤ cost)
    (byGraph : (81 ≤ kD ∧ 81 ≤ ee ∧ 81 ≤ ed) ∨
      (84 ≤ kD ∧ 78 ≤ ee ∧ 81 ≤ ed) ∨
      (83 ≤ kD ∧ 79 ≤ ee ∧ 81 ≤ ed)) : 243 ≤ cost := by omega

-- For the empty graph, j minimizes k(D_j); i is then chosen separately
-- so that ed sees a most expensive three-vertex subgraph of H_j.
theorem empty (cost kDi kDj c ee ed tail : Nat)
    (chain : kDi+ee+ed ≤ cost) (minimizer : kDj ≤ kDi)
    (refinement : c ≤ kDj) (emptyPrice : 78 ≤ ee) (restriction : tail ≤ ed)
    (coarse : 84 ≤ c) (allPrices : 77 ≤ tail)
    (byGraph : 81 ≤ tail ∨ 88 ≤ c ∨ (87 ≤ c ∧ 78 ≤ tail)) :
    243 ≤ cost := by omega

theorem exact_price (cost : Nat) (lo : 243 ≤ cost) (realized : cost ≤ 3^5) :
    cost = 243 := by omega

#print axioms estimates
#print axioms window
#print axioms compression
#print axioms weak_pair
#print axioms mixed_pair
#print axioms two_deletions
#print axioms nonempty
#print axioms empty
#print axioms exact_price
end FivePrice
