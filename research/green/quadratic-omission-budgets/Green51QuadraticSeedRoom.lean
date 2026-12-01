import Green51QuadraticMaskBudget
import Green51EventualRootRoom

/-! # Choosing a line width from a quadratic dimension budget -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51SharedLines

theorem quadratic_seed_room (c R : ℕ) :
    ∀ᶠ m : ℕ in atTop,20 ≤ m ∧ ∃ b ≤ m/2-6,
      roundBudget (c+2*m+1) R ≤ 2^b ∧ ∀ d : ℕ,seedRate c R*(m+1)^2*d ≤ 2^m →
      roundBudget (c+2*m+1) R*d*2^b ≤ 2^m := by
  let S := 1024*(c+3)*(R+1)^3
  filter_upwards [polynomial_slack S 1 (δ := 1/4) (by norm_num),eventually_ge_atTop 32] with m slack large
  let C := roundBudget (c+2*m+1) R
  have constant : C ≤ S*(m+1) := by
    have factor : c+2*m+1 ≤ (c+3)*(m+1) := by nlinarith only [Nat.zero_le (c*m)]
    calc _ ≤ 1024*((c+3)*(m+1))*(R+1)^3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ factor)
         _ = _ := by dsimp [S];ring
  have non : 0 < C := by dsimp [C,roundBudget];positivity
  let b := Nat.clog 2 C
  obtain ⟨below,above⟩ := ceiling_width C non
  have axis : b ≤ m/2-6 := by
    apply Nat.clog_le_of_le_pow
    apply constant.trans
    have exp : (1/4 : ℝ)*(m : ℝ) ≤ ((m/2-6 : ℕ) : ℝ) := by
      have h : m ≤ 4*(m/2-6) := by omega
      have cast : (m : ℝ) ≤ 4*((m/2-6 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    simp only [pow_one] at slack
    have cmp := slack.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) exp)
    rw [Real.rpow_natCast] at cmp
    exact_mod_cast cmp
  refine ⟨by omega,b,axis,below,fun d bound => ?_⟩
  calc
    C*d*2^b ≤ C*d*(2*C) := Nat.mul_le_mul_left _ above
    _ = 2*(C*C)*d := by ring
    _ ≤ 2*((S*(m+1))*(S*(m+1)))*d := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul constant constant))
    _ = seedRate c R*(m+1)^2*d := by dsimp [seedRate,S];ring
    _ ≤ _ := bound

end Green51SharedLines

#print axioms Green51SharedLines.quadratic_seed_room
