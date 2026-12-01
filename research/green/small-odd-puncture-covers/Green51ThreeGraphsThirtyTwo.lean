import Green51ThreeGraphMaskCertificate

/-! # Three graph sumsets over a binary space of dimension 5 -/

open scoped Pointwise

open Green51PunctureUnions

namespace Green51OddGraphCovers

/-- Rows encode the three graph functions in low-order-first binary coordinates. -/
def tablesThirtyTwo : Fin 3 → Array ℕ := ![#[0,1,8,15,10,31,23,4,26,25,3,6,9,30,5,20,14,18,22,12,24,16,21,27,2,28,11,19,13,7,17,29],
  #[0,0,14,8,20,0,15,29,24,26,7,3,21,3,31,15,24,5,6,29,16,25,27,20,22,9,25,0,7,12,29,16],
  #[0,12,6,12,22,14,5,27,19,29,4,12,28,6,30,2,6,23,16,7,12,9,15,12,3,16,4,17,16,23,2,3]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coveredThirtyTwo : possible 5 3 :=
  three_graphs _ tablesThirtyTwo (by decide +kernel)

end Green51OddGraphCovers

#print axioms Green51OddGraphCovers.coveredThirtyTwo
