import Green51AffineRankTest

/-! # Sixteen-label relations in eleven binary dimensions -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions
open scoped Classical Pointwise
namespace Green51ElevenRelations
local notation "F" => ZMod 2

/-- A zero-sum set of sixteen labels in eleven dimensions already forces
an affine three-space in its double. -/
theorem affine_of_sixteen_sum (A : Finset (Cube 11)) (size : A.card=16)
    (sum : (∑ a∈A,a)=0) : ∃p, FlatAt A p := by
  apply Green51AffineRankTest.of_sixteen A size sum
  have bound := Submodule.finrank_le (Green51PairedTypes.directions A)
  simpa [Cube] using bound

end Green51ElevenRelations
#print axioms Green51ElevenRelations.affine_of_sixteen_sum
