import Erdos722EveryPairSteinerOverlap
import Erdos722QuadraticOverlapScale

/-! Uniformly vanishing relative lower error across the entire size–overlap tradeoff. -/
namespace Erdos722.BlockRefinements
open Finset Filter Topology Real
noncomputable section

private theorem rank_le (d : ℕ) : tiltRank d≤d :=
  (Nat.sub_le (Nat.log 2 d) 4).trans (Nat.log_le_self 2 d)

theorem lower_error_tends (a : ℕ→ℕ) (cap : ∀ᶠ d in atTop,a d≤tiltRank d) :
    Tendsto (fun d : ℕ => lowerError (4^d) d (a d)) atTop (𝓝 0) := by
  have dec := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<4)
  have squeezed : Tendsto (fun d : ℕ => (a d:ℝ)*d/(4:ℝ)^d) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ dec
    filter_upwards [cap] with d h
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.trans (rank_le d))) (Nat.cast_nonneg _)
  have root := Real.continuous_sqrt.continuousAt.tendsto.comp squeezed
  have lim := (tendsto_const_nhds (x:=(32:ℝ))).mul root
  simpa only [lowerError,Nat.cast_pow,Nat.cast_ofNat,Function.comp_apply,sqrt_zero,mul_zero] using lim

private theorem square_above_linear {d : ℕ} (hd : 32≤d) : 4096*d^2≤4^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have e : (d+1)^2≤4*d^2 := by
      have m := Nat.mul_le_mul (by omega : d+1≤2*d) (by omega : d+1≤2*d)
      nlinarith only [m]
    have h := Nat.mul_le_mul_left 4096 e
    rw [pow_succ 4 d];nlinarith only [h,ih]

theorem lower_error_half {d a : ℕ} (hd : 32≤d) (ak : a≤tiltRank d) :
    lowerError (4^d) d a≤1/2 := by
  have ad := Nat.mul_le_mul_right d (ak.trans (rank_le d))
  have paid : 4096*(a*d)≤4^d :=
    (Nat.mul_le_mul_left _ (ad.trans_eq (pow_two d).symm)).trans (square_above_linear hd)
  have cost : (4096:ℝ)*(a*d)≤(4:ℝ)^d := by exact_mod_cast paid
  have ratio : (a:ℝ)*d/(4:ℝ)^d≤1/4096 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [cost]
  have root := sqrt_le_sqrt ratio
  have val : sqrt (1/4096:ℝ)=1/64 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  rw [val] at root
  unfold lowerError
  push_cast
  linarith only [root]

#print axioms lower_error_tends
#print axioms lower_error_half
end
end Erdos722.BlockRefinements