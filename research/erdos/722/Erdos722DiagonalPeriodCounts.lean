import Erdos722DiagonalSquareRows

/-! # Census of the labelled diagonal-equivariant tables and their period groups -/
namespace Erdos722.DiagonalPeriods

/-- Count by the order of the period group on the two input differences. -/
def periodCount (n : ℕ) := (diagonalCodes.filter (fun r => (periods (readSquare r)).card == n)).length

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem squares_census : diagonalCodes.length=112 ∧ diagonalCodes.Nodup ∧
    ∀ r∈diagonalCodes, packSquare (readSquare r)=r := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem periods_census : periodCount 4=72 ∧ periodCount 8=36 ∧ periodCount 16=4 := by decide +kernel

#print axioms squares_census
#print axioms periods_census
end Erdos722.DiagonalPeriods
