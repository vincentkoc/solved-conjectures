import Green40LogarithmicCutLaw

/-! # Harmonic distribution and sharp frequency bounds near the sphere bound -/

open Filter Finset Topology Green40 Green40DensityEndpoints Green40LogarithmicScale
  Green40SupportingClassDensities Green40ResidueDensityEndpoints Green40DensityCutIntervals
  Green40LogarithmicCutLaw
open scoped Classical ENNReal

namespace Green40HarmonicDensityDistribution

noncomputable def harmonicMass (R : ℕ) (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if (minDensity n R).toReal ≤ x then (1:ℝ)/n else 0

private noncomputable def invLength (n : ℕ) : ℝ := 1/(max 1 n : ℕ)

private theorem weight_error (n : ℕ) :
    0 ≤ (1:ℝ)/n-logWeight n ∧ (1:ℝ)/n-logWeight n ≤ invLength n-invLength (n+1) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [logWeight,invLength]
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have plus : 0 < (n : ℝ)+1 := by positivity
  have arg : 0 < ((n : ℝ)+1)/n := div_pos plus pos
  have upper := Real.log_le_sub_one_of_pos arg
  have lower := Real.one_sub_inv_le_log_of_pos arg
  have hi : ((n : ℝ)+1)/n-1=1/n := by field_simp; ring
  have lo : 1-(((n : ℝ)+1)/n)⁻¹=1/(n+1) := by field_simp; ring
  rw [hi,Real.log_div plus.ne' pos.ne'] at upper
  rw [lo,Real.log_div plus.ne' pos.ne'] at lower
  simp only [invLength,max_eq_right (show 1 ≤ n by omega),max_eq_right (show 1 ≤ n+1 by omega),logWeight,Nat.cast_add_one]
  constructor <;> linarith

theorem weight_sandwich {n : ℕ} (hn : 1 ≤ n) :
    1/((n:ℝ)+1) ≤ logWeight n ∧ logWeight n ≤ 1/(n:ℝ) := by
  have h := weight_error n
  simp only [invLength,max_eq_right hn,max_eq_right (show 1 ≤ n+1 by omega),Nat.cast_add_one] at h
  constructor <;> linarith only [h.1,h.2]

theorem mass_error (R N : ℕ) (x : ℝ) :
    0 ≤ harmonicMass R x N-logMass R x N ∧ harmonicMass R x N-logMass R x N ≤ 1 := by
  unfold harmonicMass logMass
  rw [←Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro n _
    split_ifs <;> first | exact (weight_error n).1 | simp
  · calc _ ≤ ∑ n ∈ range N, (invLength n-invLength (n+1)) := by
            apply Finset.sum_le_sum
            intro n _
            split_ifs
            · exact (weight_error n).2
            · simpa only [sub_self] using (weight_error n).1.trans (weight_error n).2
         _ = invLength 0-invLength N := by
            have h := Finset.sum_range_sub invLength N
            rw [Finset.sum_sub_distrib] at h ⊢
            linarith
         _ ≤ 1 := by simp [invLength]

theorem true_density_ge_one (R n : ℕ) : 1 ≤ (minDensity n R).toReal := by
  rw [Green40FillingClassDensities.minDensity_real,ENNReal.toReal_ofReal (by positivity)]
  apply ENNReal.one_le_ofReal.mp
  rw [←Green40FillingClassDensities.minDensity_real]
  exact sphere_bound ..

theorem harmonic_distribution {R : ℕ} (hr : 0 < R) (x : ℝ) :
    Tendsto (fun N : ℕ => harmonicMass R x N/Real.log N) atTop (𝓝 (distribution R x)) := by
  by_cases hx : 0 < x
  · have bound : Tendsto (fun N : ℕ => (harmonicMass R x N-logMass R x N)/Real.log N) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      · intro N
        exact div_nonneg (mass_error R N x).1 (Real.log_natCast_nonneg N)
      · intro N
        exact div_le_div_of_nonneg_right (mass_error R N x).2 (Real.log_natCast_nonneg N)
    have lim := (log_mass_limit hr hx).add bound
    rw [add_zero] at lim
    apply lim.congr
    intro N
    ring
  · have empty (N : ℕ) : harmonicMass R x N = 0 := by
      unfold harmonicMass
      apply Finset.sum_eq_zero
      intro n _
      exact if_neg (by have := true_density_ge_one R n; linarith)
    simp only [empty,zero_div,distribution,if_neg hx]
    exact tendsto_const_nhds

/-- The radius-one distribution bounds the frequency of all near-sphere densities from above. -/
theorem frequency_le {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 1 ≤ x) :
    distribution R x ≤ Real.log x / Real.log 2 := by
  have xpos : 0 < x := zero_lt_one.trans_le hx
  have logpos := Real.log_nonneg hx
  have bound (j : Fin R) : slice (classDensity R j.val) x ≤ Real.log x := by
    have pos := Real.log_nonneg (one_le_classDensity hr j.val)
    exact (sub_le_self _ (le_min logpos pos)).trans (min_le_left ..)
  have sum := Finset.sum_le_sum (s:=(univ : Finset (Fin R))) (fun i _ => bound i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  simp only [distribution,if_pos xpos]
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have rp : 0 < (R : ℝ) := by exact_mod_cast hr
  exact (div_le_div_iff₀ (mul_pos rp lp) lp).mpr (by nlinarith [mul_le_mul_of_nonneg_right sum lp.le])

theorem radius_one_frequency {x : ℝ} (lo : 1 ≤ x) (hi : x ≤ 2) :
    distribution 1 x = Real.log x/Real.log 2 := by
  have eq := lower_endpoint (by decide : 0 < 1)
  simp [radius_one.1] at eq
  have cl : classDensity 1 0=1 :=
    le_antisymm (ENNReal.ofReal_le_one.mp eq.ge) (one_le_classDensity (by decide) 0)
  have xp := zero_lt_one.trans_le lo
  simp [distribution,Green40LogarithmicCutLaw.slice,cl,xp,min_eq_left (Real.log_le_log xp hi),min_eq_right (Real.log_nonneg lo)]

theorem sphere_frequency {R : ℕ} (hr : 0 < R) : distribution R 1 = 0 := by
  simp only [distribution,zero_lt_one,if_true,Green40LogarithmicCutLaw.slice,Real.log_one]
  have zero (j : Fin R) : min 0 (Real.log (2*classDensity R j.val))-min 0 (Real.log (classDensity R j.val)) = 0 := by
    have c := one_le_classDensity hr j.val
    rw [min_eq_left (Real.log_nonneg (by linarith)),min_eq_left (Real.log_nonneg c),sub_self]
  simp [zero]

#print axioms weight_sandwich
#print axioms mass_error
#print axioms harmonic_distribution
#print axioms frequency_le
#print axioms radius_one_frequency
#print axioms sphere_frequency
end Green40HarmonicDensityDistribution
