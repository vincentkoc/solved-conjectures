import Green51SystematicChecks

/-! # Four finite rows realizing the initial fibre sizes -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green51SystematicChecks Green50Downsets
open scoped Pointwise

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def seed4 : Finset (Cube 3) := rows 3 [0, 3, 4, 6]

theorem seed4_hole :
    seed4.card=4 ∧ (0 : Cube 3) ∈ seed4 ∧ point 3 1 ≠ 0 ∧
    seed4+seed4=univ.erase (point 3 1) := by decide +kernel

def seed8 : Finset (Cube 4) := rows 4 [0, 3, 4, 6, 8, 10, 12, 14]

theorem seed8_hole :
    seed8.card=8 ∧ (0 : Cube 4) ∈ seed8 ∧ point 4 1 ≠ 0 ∧
    seed8+seed8=univ.erase (point 4 1) := by decide +kernel

def seed10 : Finset (Cube 5) := rows 5 [0, 2, 8, 13, 17, 18, 21, 22, 27, 29]

theorem seed10_hole :
    seed10.card=10 ∧ (0 : Cube 5) ∈ seed10 ∧ point 5 1 ≠ 0 ∧
    seed10+seed10=univ.erase (point 5 1) := by decide +kernel

def seed16 : Finset (Cube 6) := rows 6 [0, 5, 7, 12, 20, 22, 26, 28, 34, 36, 41, 42, 45, 48, 55, 58]

theorem seed16_hole :
    seed16.card=16 ∧ (0 : Cube 6) ∈ seed16 ∧ point 6 1 ≠ 0 ∧
    seed16+seed16=univ.erase (point 6 1) := by decide +kernel

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.seed4
#print axioms Green51PossibleRootFibres.seed4_hole
#print axioms Green51PossibleRootFibres.seed8
#print axioms Green51PossibleRootFibres.seed8_hole
#print axioms Green51PossibleRootFibres.seed10
#print axioms Green51PossibleRootFibres.seed10_hole
#print axioms Green51PossibleRootFibres.seed16
#print axioms Green51PossibleRootFibres.seed16_hole
