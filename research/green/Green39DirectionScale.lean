import Green39AdaptiveAffineHoles
import Green39CouponWindowScale

/-! # Integer cutoffs for the sparse-direction error bounds -/

open Filter Topology Real Green39AdaptiveAffineHoles Green39CouponWindowScale

namespace Green39DirectionScale

def cutoff (k : ℕ) : ℕ := k.sqrt.sqrt.sqrt

theorem bounds (k : ℕ) : (cutoff k)^8≤k ∧ k<(cutoff k+1)^8 := by
  let a := k.sqrt
  let b := a.sqrt
  let J := cutoff k
  have a0 : a^2≤k := Nat.sqrt_le' k
  have b0 : b^2≤a := Nat.sqrt_le' a
  have j0 : J^2≤b := Nat.sqrt_le' b
  have a1 : k<(a+1)^2 := Nat.lt_succ_sqrt' k
  have b1 : a+1≤(b+1)^2 := Nat.lt_succ_sqrt' a
  have j1 : b+1≤(J+1)^2 := Nat.lt_succ_sqrt' b
  constructor
  · change J^8≤k
    calc
      _ = ((J^2)^2)^2 := by ring
      _ ≤ (b^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left j0 2) 2
      _ ≤ a^2 := Nat.pow_le_pow_left b0 2
      _ ≤ _ := a0
  · change k<(J+1)^8
    calc
      _ < (a+1)^2 := a1
      _ ≤ ((b+1)^2)^2 := Nat.pow_le_pow_left b1 2
      _ ≤ (((J+1)^2)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left j1 2) 2
      _ = _ := by ring

theorem top : Tendsto cutoff atTop atTop := sqrt_top.comp (sqrt_top.comp sqrt_top)

theorem log_bound {k : ℕ} (j2 : 2≤cutoff k) : log (k:ℝ) ≤ 16*log (cutoff k) := by
  let J := cutoff k
  have jp : 0<J := by dsimp [J];omega
  have kp : 0<k := (Nat.pow_pos jp).trans_le (bounds k).1
  have n : J+1≤J^2 := by have := Nat.mul_le_mul_right J j2;nlinarith
  have high := (bounds k).2.le.trans (Nat.pow_le_pow_left n 8)
  have cmp : (k:ℝ) ≤ (J:ℝ)^16 := by exact_mod_cast (high.trans_eq (show (J^2)^8=J^16 by ring))
  have h := log_le_log (by exact_mod_cast kp) cmp
  simpa only [log_pow,Nat.cast_ofNat] using h

theorem log_small : Tendsto (fun k : ℕ => log k/(cutoff k:ℝ)) atTop (𝓝 0) := by
  have loss := (log_loss 1).comp top
  have bound := loss.const_mul 16
  simp only [pow_one,mul_zero] at bound
  apply squeeze_zero' _ _ bound
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k kp
    exact div_nonneg (log_nonneg (by exact_mod_cast kp)) (Nat.cast_nonneg _)
  · filter_upwards [top.eventually_ge_atTop (2:ℕ)] with k h
    have v := div_le_div_of_nonneg_right (log_bound h) (Nat.cast_nonneg (α:=ℝ) (cutoff k))
    exact v.trans_eq (by dsimp;ring)

#print axioms bounds
#print axioms log_small

end Green39DirectionScale
