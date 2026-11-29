import Green35SidonSamplingMoments

/-! # A two-sided bound for the exponential tilt of matched pairs -/

open scoped Pointwise

open Real
namespace Green51PartitionConcentration

theorem two_sided_tilt {v : ℝ} (pos : 0 ≤ v) (small : v ≤ 1/2) :
    exp v-1-v ≤ 2*v^2 ∧ exp (-v)-1+v ≤ 2*v^2 := by
  have lt : v < 1 := by linarith
  have p : 0 < 1-v := by linarith
  have q : 0 < 1+v := by positivity
  constructor
  · have bound := exp_bound_div_one_sub_of_interval pos lt
    have cmp : 1/(1-v) ≤ 1+v+2*v^2 := by
      apply (div_le_iff₀ p).mpr
      nlinarith only [mul_nonneg (sq_nonneg v) (show 0≤1-2*v by linarith)]
    linarith
  · have a : 1+v ≤ exp v := by linarith only [add_one_le_exp v]
    have bound : exp (-v) ≤ 1/(1+v) := by rw [exp_neg,one_div];exact inv_anti₀ q a
    have cmp : 1/(1+v) ≤ 1-v+2*v^2 := by
      apply (div_le_iff₀ q).mpr
      nlinarith only [sq_nonneg v,mul_nonneg (sq_nonneg v) pos]
    linarith

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.two_sided_tilt
