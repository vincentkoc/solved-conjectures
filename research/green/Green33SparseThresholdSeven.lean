import Green33SparseMixedFactors

/-! Equality in the center-pair threshold is insufficient in the
cyclic group of order seven. -/
namespace Green33SparseReflection
open Finset Green33TranslateOverlap Green33BipartiteEnergy
open scoped Pointwise

set_option maxRecDepth 8000 in
/-- The exact finite criterion requires its strict inequality. The
mixed difference profile here even has a zero entry. -/
theorem equality_at_seven :
    let A:Finset (ZMod 7):={0,1,3}
    let C:Finset (ZMod 7):={0,1,5}
    let T:=candidateCenters (surplus A C) (surplus A (-C))
    A+C=univ ∧ T={1,5,6} ∧ T.card.choose 2*maxDifference C=C.card ∧
    mixed A (-C) 4=0 ∧ ¬∃ t:ZMod 7,∀ z,mixed A (-C) (z-t)=mixed A C z := by
  decide

#print axioms equality_at_seven
end Green33SparseReflection
