import Green51AffineRankTest

/-! # Distinct odd subset sums at a marked point -/

open Finset
open scoped Classical
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

def representations (A : Finset G) (j : ℕ) (x : G) :=
  (A.powersetCard j).filter fun T => (∑a∈T,a)=x

end Green51SaturationBounds
#print axioms Green51SaturationBounds.representations
