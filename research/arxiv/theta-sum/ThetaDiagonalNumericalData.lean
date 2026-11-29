import ThetaDiagonalBernoulliTable

/-! Exact rational endpoint comparisons at truncation order ten. -/
namespace Arxiv.«2501.03234».ThetaDiagonalNumericalData
open Finset ThetaDiagonalBernoulliTable

def tabOuter (r : ℕ) := 2*tabRatio r/(2:ℚ)^(2*r+1)
def tabOdd (r : ℕ) := (1-((2:ℚ)^(2*r+2))⁻¹)*tabRatio r
def pos (x : ℚ) := ∑ r∈range 10,
    tabOuter r*tabOdd r*2/(2*(r:ℚ)+1)*x^(4*r+2)
def neg (x : ℚ) := ∑ r∈range 10,∑ s∈range 10,
    tabOuter r*tabOdd r*tabOuter s/(2*(r:ℚ)+2*(s:ℚ)+3)*x^(4*r+2*s+4)

def lo : ℚ := 3.14159265
def hi : ℚ := 3.14159266
def tail : ℚ := 1/2*(1/4)^10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1400000 in
theorem bounds :
    (0.2940766:ℚ)<pos lo-neg hi-tail ∧ pos hi-neg lo+tail<(0.2940777:ℚ) := by
  decide +kernel

#print axioms bounds
end Arxiv.«2501.03234».ThetaDiagonalNumericalData
