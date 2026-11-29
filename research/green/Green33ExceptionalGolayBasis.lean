import Mathlib

/-! Zhang and Ge's dimension-eleven construction (Proposition 3.14),
in polynomial coordinates modulo X⁵+2X+1 over the ternary field. The
22 points are the powers of X¹¹ in the additive group of the field. -/
namespace Green33ExceptionalOrder
open Finset
open scoped Pointwise

abbrev Space := Fin 5 → ZMod 3

def golayLabels : Finset Space :=
  {![1,0,0,0,0],
   ![0,1,1,1,0],
   ![1,1,2,2,0],
   ![2,0,1,1,2],
   ![2,0,0,2,2],
   ![2,2,1,1,2],
   ![2,0,2,1,1],
   ![2,1,0,2,0],
   ![1,2,2,0,0],
   ![1,0,0,2,1],
   ![0,1,0,2,2],
   ![2,0,0,0,0],
   ![0,2,2,2,0],
   ![2,2,1,1,0],
   ![1,0,2,2,1],
   ![1,0,0,1,1],
   ![1,1,2,2,1],
   ![1,0,1,2,2],
   ![1,2,0,1,0],
   ![2,1,1,0,0],
   ![2,0,0,1,2],
   ![0,2,0,1,1]}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem golay_basis : golayLabels.card=22 ∧ golayLabels+golayLabels=univ := by
  decide +kernel

#print axioms golay_basis
end Green33ExceptionalOrder
