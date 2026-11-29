import ThetaMultipleHarmonicError
import ThetaDiagonalOuterRate

/-! Finite main terms for the exact divisible cotangent diagonal. -/
namespace Arxiv.«2501.03234».ThetaDiagonalFiniteModel
open Finset Real ThetaDivisibleDiagonal ThetaReciprocalCutoff ThetaCotangentTriangle
noncomputable section

def c := (eulerMascheroniConstant+log 2+log (2/π))/2
def main (p : ℕ) (u : ℝ) := (log (p:ℝ)-log u)/2+c
def partialMain (p : ℕ) := ∑ j∈range (p/2),((2*(j:ℝ)+1)^2)⁻¹*main p (2*j+1)

#print axioms c
end
end Arxiv.«2501.03234».ThetaDiagonalFiniteModel
