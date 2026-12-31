import Std
namespace Cells

theorem minimum12 (a b c d e f g h i j k l : Nat)
    (corners : 15≤a+d+k+l)
    (sides : 15≤b+c ∧ 15≤e+h) (middle : 15≤f+g ∧ 15≤i+j) :
    75 ≤ a+b+c+d+e+f+g+h+i+j+k+l := by omega

theorem strip (e k n : Nat) (size : e+k≤36) (union : n≤e+k)
    (low : 35≤n) :
    (e+k=n ∧ (n=35 ∨ n=36)) ∨ (e+k=36 ∧ n=35) := by omega

theorem noLoss35 (a b c d q : Nat) (h : a+b+c+d=35)
    (union : q≤a+b) (keep : 35≤q+c+d) : q=a+b := by omega

theorem lastPair (a b c d : Nat)
    (eq : a+b=15 ∨ a+b=16)
    (union : c+d=a+b) (low : 15≤c) :
    (c=a+b ∧ d=0) ∨ (c=15 ∧ d=1 ∧ a+b=16) := by omega

theorem expansionCost :
    (10:Nat)*576*768*2*9^3=6449725440 ∧
    2149908480+6449725440=8599633920 ∧
    27+108+54+54+108+54+27+54+54+108+27+54=9^3 := by decide

theorem labelCost :
    21*24^5=167215104 ∧
    4250106-4245318=4788 ∧ 4250484-4245570=4914 := by decide

#print axioms minimum12
#print axioms strip
#print axioms noLoss35
#print axioms lastPair
#print axioms expansionCost
#print axioms labelCost
end Cells
