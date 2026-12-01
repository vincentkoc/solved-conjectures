import Green51BinaryCriticalMassRecurrence

/-! # an explicit series for each critical missed-target probability -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51CubicMatrixProfile

noncomputable def coefficient (d n j : ℕ) : ℝ :=
  ((2:ℝ)^n/2^(d+1))^j*(1/2:ℝ)^(j.choose 2)

theorem coefficient_step (d n j : ℕ) :
    coefficient d n (j+1)=coefficient d n j*((2:ℝ)^n/2^(d+j+1)) := by
  have exp : (j+1).choose 2=j.choose 2+j := by rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]
  unfold coefficient
  rw [exp,pow_succ,pow_add,show d+j+1=(d+1)+j by omega,(pow_add (2:ℝ) (d+1) j)]
  simp only [one_div_pow]
  field_simp
  <;> ring

theorem finite_mass_expansion (d n k : ℕ) :
    criticalMass d n =
      (∑ j∈Finset.range k,(-1:ℝ)^j*coefficient d n (j+1))+
        (-1:ℝ)^k*coefficient d n k*criticalMass (d+k) n := by
  induction k with
  | zero => simp [coefficient]
  | succ k ih =>
    conv_lhs => rw [ih]
    rw [mass_row (d+k) n,Finset.sum_range_succ,pow_succ,coefficient_step]
    have off : d+(k+1)=d+k+1 := by omega
    rw [off]
    ring

theorem expansion_error (d n k : ℕ) :
    |criticalMass d n-(∑ j∈Finset.range k,(-1:ℝ)^j*coefficient d n (j+1))| ≤
      coefficient d n k := by
  rw [finite_mass_expansion d n k,add_sub_cancel_left,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have pos : 0 ≤ coefficient d n k := by unfold coefficient;positivity
  rw [abs_of_nonneg pos,abs_of_nonneg (mass_unit _ _).1]
  exact mul_le_of_le_one_right pos (mass_unit _ _).2

theorem coefficient_tends_zero (d n : ℕ) :
    Tendsto (coefficient d n) atTop (𝓝 0) := by
  let h := n+1
  have step (k : ℕ) (hk : h ≤ k) : coefficient d n (k+1) ≤ coefficient d n k*(1/2) := by
    rw [coefficient_step]
    apply mul_le_mul_of_nonneg_left _ (by unfold coefficient;positivity)
    rw [div_le_iff₀ (by positivity)]
    have same : (2:ℝ)^n*2=2^(n+1) := (pow_succ _ _).symm
    have le : (2:ℝ)^(n+1) ≤ 2^(d+k+1) := pow_le_pow_right₀ (by norm_num) (by dsimp [h] at hk;omega)
    linarith only [same,le]
  have decay (j : ℕ) : coefficient d n (h+j) ≤ coefficient d n h*(1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [←Nat.add_assoc,pow_succ,←mul_assoc]
      exact (step _ (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  apply (tendsto_add_atTop_iff_nat h).mp
  have hz : Tendsto (fun j : ℕ => coefficient d n h*(1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul (coefficient d n h)
  apply squeeze_zero (fun j => by unfold coefficient;positivity) _ hz
  intro j
  change coefficient d n (j+h) ≤ _
  rw [Nat.add_comm j h]
  exact decay j

theorem series_limit (d n : ℕ) :
    Tendsto (fun k => ∑ j∈Finset.range k,(-1:ℝ)^j*coefficient d n (j+1)) atTop (𝓝 (criticalMass d n)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (coefficient_tends_zero d n)
  intro k
  rw [dist_comm,Real.dist_eq]
  exact expansion_error d n k

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.coefficient
#print axioms Green51CubicMatrixProfile.coefficient_step
#print axioms Green51CubicMatrixProfile.finite_mass_expansion
#print axioms Green51CubicMatrixProfile.expansion_error
#print axioms Green51CubicMatrixProfile.coefficient_tends_zero
#print axioms Green51CubicMatrixProfile.series_limit
