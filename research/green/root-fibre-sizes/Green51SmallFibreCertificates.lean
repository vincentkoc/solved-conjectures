import Green51RootFibreMaskData

/-! # Finite refutation certificates for small binary fibres -/

open scoped Pointwise

namespace Green51PossibleRootFibres

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def trace5 : List ℕ :=
  [3]

theorem certificate5 :
    refute (edges 5) (forbidden 5) 1 [0, 2 ^ 5 ^^^ 15] trace5 = some [] := by
  decide +kernel

def trace6 : List ℕ :=
  [3, 10, 7, 7]

theorem certificate6 :
    refute (edges 6) (forbidden 6) 2 [0, 2 ^ 6 ^^^ 15] trace6 = some [] := by
  decide +kernel

def trace7 : List ℕ :=
  [3, 12, 10, 5, 12, 9, 4, 8, 9, 5, 8, 10, 4, 8, 9, 5, 8, 10, 4, 8]

theorem certificate7 :
    refute (edges 7) (forbidden 7) 3 [0, 2 ^ 7 ^^^ 15] trace7 = some [] := by
  decide +kernel

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.trace5
#print axioms Green51PossibleRootFibres.certificate5
#print axioms Green51PossibleRootFibres.trace6
#print axioms Green51PossibleRootFibres.certificate6
#print axioms Green51PossibleRootFibres.trace7
#print axioms Green51PossibleRootFibres.certificate7
