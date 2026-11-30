import Green39PrimeLogApproximation

/-! # The ordinary weak prime number theorem supplies logarithmic prime spacing -/

open Filter Topology ArithmeticFunction Finset Real Chebyshev Green39PrimeLogApproximation

namespace Green39ThetaSpacingInput

def MangoldtLimit : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ range n, vonMangoldt i)/(n:ℝ)) atTop (𝓝 1)

theorem theta_limit (input : MangoldtLimit) : ThetaLimit := by
  have up : Tendsto (fun x : ℝ => ⌊x⌋₊+1) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_succ ⌊x⌋₊) tendsto_nat_floor_atTop
  have inv : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have rat : Tendsto (fun x : ℝ => ((⌊x⌋₊+1:ℕ):ℝ)/x) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using (tendsto_nat_floor_div_atTop (R:=ℝ)).add inv
  have total : Tendsto (fun x : ℝ => psi x/x) atTop (𝓝 1) := by
    have prod := (input.comp up).mul rat
    rw [one_mul] at prod
    apply prod.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    change ((∑ i ∈ range (⌊x⌋₊+1),vonMangoldt i)/((⌊x⌋₊+1:ℕ):ℝ))*(((⌊x⌋₊+1:ℕ):ℝ)/x)=_
    rw [psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
    field_simp
  obtain ⟨C,bound⟩ := psi_sub_theta_le_mul_sqrt
  have tiny : Tendsto (fun x : ℝ => C/sqrt x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have delta : Tendsto (fun x : ℝ => (psi x-theta x)/x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ tiny
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      exact div_nonneg (sub_nonneg.mpr (theta_le_psi x)) xp.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      have root := Real.sqrt_pos.mpr xp
      have b := div_le_div_of_nonneg_right (bound x) xp.le
      apply b.trans_eq
      apply (div_eq_div_iff xp.ne' root.ne').mpr
      rw [mul_assoc,Real.mul_self_sqrt xp.le]
  have law := total.sub delta
  simpa only [ThetaLimit,sub_div,sub_sub_cancel,sub_zero] using law

#print axioms theta_limit

end Green39ThetaSpacingInput
