import Erdos722JointUnmarkedClassLevels

/-! # Uniform decay of the error in normalized level counts -/
namespace Erdos722.UnmarkedClassLaw
open ConjugacyMultiplicity Filter
open scoped Topology
noncomputable section

theorem allowance_limit :
    Tendsto (fun d : ℕ => (errorAllowance d:ℝ)/(d:ℝ)^3) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have g := (((tendsto_const_nhds (x:=(84:ℝ))).mul h).add
    ((tendsto_const_nhds (x:=(2352:ℝ))).mul (h.pow 2))).add
    ((tendsto_const_nhds (x:=(21952:ℝ))).mul (h.pow 3))
  simp only [mul_zero,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),add_zero] at g
  apply Tendsto.congr' _ g
  filter_upwards [eventually_gt_atTop 0] with d hd
  have nz : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  dsimp [errorAllowance]
  push_cast
  field_simp

theorem normalized_level_limit {k s : ℕ → ℕ} {z : ℝ}
    (hz : Tendsto (fun d : ℕ => (residual (d-k d) (s d):ℝ)/d) atTop (𝓝 z)) :
    Tendsto (fun d : ℕ => (108:ℝ)*levelSize d (k d) (s d)/(d:ℝ)^3) atTop (𝓝 (z^3)) := by
  have lower := (hz.pow 3).sub allowance_limit
  have upper := (hz.pow 3).add allowance_limit
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards with d
    obtain ⟨hh,_⟩ := joint_error d (k d) (s d)
    have h : (residual (d-k d) (s d):ℝ)^3≤108*levelSize d (k d) (s d)+errorAllowance d := by exact_mod_cast hh
    rw [div_pow,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards with d
    obtain ⟨_,hh⟩ := joint_error d (k d) (s d)
    have h : 108*(levelSize d (k d) (s d):ℝ)≤(residual (d-k d) (s d):ℝ)^3+errorAllowance d := by exact_mod_cast hh
    rw [div_pow,←add_div]
    exact div_le_div_of_nonneg_right h (by positivity)

#print axioms allowance_limit
#print axioms normalized_level_limit
end
end Erdos722.UnmarkedClassLaw
