import Green40DensityClusterInterval
import Green40AllLengthsRadiusTwo

/-! # The cluster intervals at radii zero, one and two -/

open Filter Topology Green40 Green40OptimalRedundancy Green40DensityClusterInterval
  Green40BallVolumeGrowth Green40CodeBasisThreshold Green40AllLengthsRadiusTwo
  Green33AllOddBinaryBases
open scoped ENNReal

namespace Green40DensityEndpoints

theorem sphere_bound (N r : ℕ) : 1 ≤ minDensity N r := by
  obtain ⟨V,cov,ord⟩ := attained r N
  have onto : Function.Surjective (fun u : hammingBall N r => V.mkQ u.val) := by
    intro z
    obtain ⟨b,hb,eq⟩ := quotient_covered V cov z
    exact ⟨⟨b,hb⟩,eq⟩
  have card := Nat.card_le_card_of_surjective _ onto
  rw [ord] at card
  rw [density_at_capacity,ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inr (by simp)),one_mul]
  exact_mod_cast card

theorem one_le_f (r : ℕ) : 1 ≤ f r := le_liminf_of_le (by isBoundedDefault)
  (Eventually.of_forall (fun n => sphere_bound n r))

theorem radius_zero : f 0=1 ∧ f_all 0=1 := by
  have h (n : ℕ) : minDensity n 0=1 := by
    apply le_antisymm _ (sphere_bound ..)
    have vzero : vol 0 n=1 := by
      rw [vol_eq]
      change (∑ i : Fin 1, n.choose i.val)=1
      simp
    rw [density_at_capacity,vzero,Nat.cast_one,one_div]
    exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  simp [f,f_all,h]

theorem radius_one : f 1=1 ∧ f_all 1=2 := by
  have bound : f_all 1≤2 := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have sq : 2^n.log2≤n := Nat.log2_self_le (by omega)
    have cap := (full_columns (by decide : 0<1) n.log2).trans (capacity_mono 1 sq)
    have div : minDensity n 1≤(vol 1 n:ℝ≥0∞)/2^n.log2 := by
      rw [density_at_capacity]
      exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ≥0∞)) cap) _
    apply div.trans
    rw [ENNReal.div_le_iff (by positivity) (by simp)]
    have vol1 : vol 1 n=n+1 := by simp [vol_eq,Fin.sum_univ_two,add_comm]
    rw [vol1]
    have h : n<2^(n.log2+1) := Nat.lt_log2_self
    rw [pow_succ'] at h
    exact_mod_cast h
  have jump := twice_liminf_le_limsup (by decide : 0<1)
  have low := one_le_f 1
  have le : (2:ℝ≥0∞)*f 1 ≤ 2*1 := by simpa using jump.trans bound
  have eq : f 1=1 := le_antisymm ((ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞)≠0) (by simp)).mp le) low
  exact ⟨eq,le_antisymm bound (by simpa [eq] using jump)⟩

private theorem radius_two_liminf : f 2=1 := by
  have idx : Tendsto oddMinimum atTop atTop := by
    have h : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B => ⟨B,fun m hm => by omega⟩
    exact Green40RedundancyCutoff.size_unbounded.comp h
  have lim : Tendsto (fun m => Green40PlateauDensity.ratio (oddMinimum m) (2*m+1)) atTop (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp odd_covering_density
    rw [ENNReal.ofReal_one] at h
    apply h.congr
    intro m
    change ENNReal.ofReal (_ / (2:ℝ)^(2*m+1)) = _
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    rfl
  apply le_antisymm _ (one_le_f 2)
  apply (liminf_le_iff).mpr
  intro z hz
  rw [frequently_atTop]
  intro B
  obtain ⟨m,hm,hi⟩ := ((lim.eventually_lt_const hz).and (idx.eventually_ge_atTop B)).exists
  refine ⟨oddMinimum m,hi,?_⟩
  exact (Green40PlateauDensity.density_le (show basisSize (2*m+1)≤oddMinimum m+1 from Nat.le_succ _)).trans_lt hm

/-- All limiting densities at radius two, including both endpoints. The
length-liminf endpoint uses the previously attributed odd-redundancy seeds. -/
theorem radius_two_clusters :
    ∃ c : ℝ, Real.sqrt 2≤c ∧ c≤51/32 ∧
    Tendsto (fun n => (basisSize (2*n):ℝ)/2^n) atTop (𝓝 c) ∧
    ∀ x : ℝ≥0∞, MapClusterPt x atTop (fun n => minDensity n 2) ↔ x∈Set.Icc 1 (ENNReal.ofReal (c^2)) := by
  obtain ⟨c,lo,hi,hc,eq⟩ := f_all_two
  exact ⟨c,lo,hi,hc,fun x => by simpa [radius_two_liminf,eq] using cluster_interval 2 x⟩

#print axioms sphere_bound
#print axioms one_le_f
#print axioms radius_zero
#print axioms radius_one
#print axioms radius_two_clusters
end Green40DensityEndpoints
