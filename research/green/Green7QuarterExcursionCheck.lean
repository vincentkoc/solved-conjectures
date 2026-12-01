import Green7SeedExcursions

/-! Finite certificate for the initial Ulam values through 114. -/

namespace Green7QuarterExcursionCheck

open Green7SeedExcursions

def seed (v : ℕ) : Bool := (20856180116314614100906766789585246 : ℕ).testBit v

theorem value_table : ∀ n : Fin 115, seed n = decide (n.val ∈ [1,2,3,4,6,8,11,13,16,18,26,28,36,38,47,48,53,57,62,69,72,77,82,87,97,99,102,106,114].toFinset) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 2048 in
theorem excursions_checked : check seed 1 4 15 188 0 0 [] = true := by
  decide +kernel

end Green7QuarterExcursionCheck
