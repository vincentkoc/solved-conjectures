import Green51ThreeGraphMaskCertificate

/-! # Three graph sumsets over a binary space of dimension 3 -/

open scoped Pointwise

open Green51PunctureUnions

namespace Green51OddGraphCovers

/-- Rows encode the three graph functions in low-order-first binary coordinates. -/
def tablesEight : Fin 3 → Array ℕ := ![#[0,1,3,4,5,6,7,2],
  #[0,3,4,1,6,7,3,4],
  #[0,6,6,6,2,6,5,7]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coveredEight : possible 3 3 :=
  three_graphs _ tablesEight (by decide +kernel)

end Green51OddGraphCovers

#print axioms Green51OddGraphCovers.coveredEight
