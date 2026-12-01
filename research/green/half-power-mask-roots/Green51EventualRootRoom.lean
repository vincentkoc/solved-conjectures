import Green51BinaryHalfScaleBudgets
import Green51LineRepairPowerBounds

/-! # A sufficient omission budget with a fourth power of the dimension -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51SharedLines

theorem polynomial_slack (A k : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ((A*(m+1)^k : ℕ) : ℝ) ≤ (2 : ℝ)^(δ*m) := by
  let C := (A+1)*2^k
  let base : ℝ := 2^δ
  have cp : 0 < (C : ℝ) := by dsimp [C];positivity
  have bp : 1 < base := Real.one_lt_rpow (by norm_num) dp
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt k bp).eventually
    (gt_mem_nhds (one_div_pos.mpr cp))
  filter_upwards [limit,eventually_ge_atTop 1] with m hm mp
  change (m : ℝ)^k/base^m < 1/C at hm
  rw [div_lt_div_iff₀ (pow_pos (by linarith : 0 < base) _) cp,one_mul] at hm
  have step : A*(m+1)^k ≤ C*m^k := by
    calc _ ≤ (A+1)*(2*m)^k := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) _)
         _ = C*m^k := by rw [mul_pow];dsimp [C];ring
  have realStep : ((A*(m+1)^k : ℕ) : ℝ) ≤ (C : ℝ)*(m : ℝ)^k := by exact_mod_cast step
  apply realStep.trans
  rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
  simpa [base,mul_comm] using hm.le

def seedRate (c R : ℕ) := 2*(1024*(c+3)*(R+1)^3)^2

theorem ceiling_width (x : ℕ) (pos : 0 < x) :
    x ≤ 2^(Nat.clog 2 x) ∧ 2^(Nat.clog 2 x) ≤ 2*x := by
  refine ⟨Nat.le_pow_clog (by decide) x,?_⟩
  cases hc : Nat.clog 2 x with
  | zero => simp only [pow_zero];omega
  | succ j =>
    have less : j < Nat.clog 2 x := by omega
    have bound := Nat.pow_lt_of_lt_clog less
    rw [pow_succ];omega

theorem seed_room (c R : ℕ) :
    ∀ᶠ m : ℕ in atTop,20 ≤ m ∧ ∃ b ≤ m/2-6,
      overhead m (c+2*m+1) R ≤ 2^b ∧ ∀ d : ℕ,seedRate c R*(m+1)^4*d ≤ 2^m →
      overhead m (c+2*m+1) R*d*2^b ≤ 2^m := by
  let S := 1024*(c+3)*(R+1)^3
  filter_upwards [polynomial_slack S 2 (δ := 1/4) (by norm_num),eventually_ge_atTop 32] with m slack large
  let C := overhead m (c+2*m+1) R
  have constant : C ≤ S*(m+1)^2 := by
    have factor : c+2*m+1 ≤ (c+3)*(m+1) := by nlinarith only [Nat.zero_le (c*m)]
    calc _ ≤ 1024*((m+1)*((c+3)*(m+1)))*(R+1)^3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ factor))
         _ = _ := by dsimp [S];ring
  have non : 0 < C := by dsimp [C,overhead];positivity
  let b := Nat.clog 2 C
  obtain ⟨below,above⟩ := ceiling_width C non
  have axis : b ≤ m/2-6 := by
    apply Nat.clog_le_of_le_pow
    apply constant.trans
    have exp : (1/4 : ℝ)*(m : ℝ) ≤ ((m/2-6 : ℕ) : ℝ) := by
      have h : m ≤ 4*(m/2-6) := by omega
      have cast : (m : ℝ) ≤ 4*((m/2-6 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    have cmp := slack.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) exp)
    rw [Real.rpow_natCast] at cmp
    exact_mod_cast cmp
  refine ⟨by omega,b,axis,below,fun d bound => ?_⟩
  calc
    C*d*2^b ≤ C*d*(2*C) := Nat.mul_le_mul_left _ above
    _ = 2*(C*C)*d := by ring
    _ ≤ 2*((S*(m+1)^2)*(S*(m+1)^2))*d := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul constant constant))
    _ = seedRate c R*(m+1)^4*d := by dsimp [seedRate,S];ring
    _ ≤ _ := bound

end Green51SharedLines

#print axioms Green51SharedLines.polynomial_slack
#print axioms Green51SharedLines.ceiling_width
#print axioms Green51SharedLines.seed_room
