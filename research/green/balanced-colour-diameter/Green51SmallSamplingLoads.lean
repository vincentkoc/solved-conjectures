import Green51OmissionMomentScales

/-! # Negligible dependence errors at a logarithmic quadratic sampling load -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

theorem vanish_by_square (x b : ℕ → ℝ) (hp : ∀ᶠ n in atTop,0≤x n)
    (ub : ∀ᶠ n in atTop,x n^2≤b n) (bz : Tendsto b atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have sq := squeeze_zero' (Eventually.of_forall fun n => sq_nonneg (x n)) ub bz
  have h := sq.sqrt
  rw [sqrt_zero] at h
  apply h.congr'
  filter_upwards [hp] with n hn using sqrt_sq hn

theorem logarithmic_samples (N x : ℕ → ℝ) (grow : Tendsto N atTop atTop)
    (pos : ∀ᶠ n in atTop,1≤x n) (bound : ∀ᶠ n in atTop,x n^2 ≤ 6*N n*log (N n)) :
    Tendsto (fun n => x n/N n) atTop (𝓝 0) ∧
    Tendsto (fun n => (x n+1)^3/(N n)^2) atTop (𝓝 0) := by
  have big := grow.eventually_gt_atTop 1
  have z (j : ℕ) : Tendsto (fun n => (log (N n))^j/N n) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n:=j)).tendsto_div_nhds_zero.comp grow
  constructor
  · apply vanish_by_square _ (fun n => 6*((log (N n))^1/N n))
    · filter_upwards [big,pos] with n hn hx; positivity
    · filter_upwards [big,bound] with n hn hx
      have np : 0<N n := by linarith
      rw [div_pow,pow_one,←mul_div_assoc]
      apply (div_le_div_iff₀ (sq_pos_of_pos np) np).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hx np.le]
    · simpa using (z 1).const_mul 6
  · apply vanish_by_square _ (fun n => 13824*((log (N n))^3/N n))
    · filter_upwards [big,pos] with n hn hx; positivity
    · filter_upwards [big,pos,bound] with n hn hx hb
      have np : 0<N n := by linarith
      have near : (x n+1)^2 ≤ 4*x n^2 := by nlinarith only [sq_nonneg (x n-1),hx]
      have powbound := pow_le_pow_left₀ (sq_nonneg (x n+1)) (near.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) 3
      rw [div_pow,←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) np).mpr
      nlinarith only [mul_le_mul_of_nonneg_right powbound np.le]
    · simpa using (z 3).const_mul 13824

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.vanish_by_square
#print axioms Green51BalancedOmissions.logarithmic_samples
