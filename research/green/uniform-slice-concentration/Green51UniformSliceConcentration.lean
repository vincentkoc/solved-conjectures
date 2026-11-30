import Green51CriticalSliceConcentration

/-! # Uniform concentration over all multiplicity thresholds for a fixed-size subset -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51PopularLayers Green51PopularGraphDimensions Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

noncomputable def full_mean (n s h : ℕ) : ℝ :=
  (∑ A∈slice n s, ((popular A h).card:ℝ))/(slice n s).card

theorem full_layer_count {n : ℕ} (A : Finset (Cube n)) (h : ℕ) :
    (popular A h).card=punctured_layer A h+(if h≤A.card then 1 else 0) := by
  classical
  have zero : (representatives A 0).card=A.card := by simp [representatives]
  have mem : 0∈popular A h ↔ h≤A.card := by simp [popular,zero]
  by_cases p : h≤A.card
  · simpa [punctured_layer,p] using (card_erase_add_one (mem.mpr p)).symm
  · simp [punctured_layer,p,erase_eq_of_notMem (mt mem.mp p)]

noncomputable def full_failures (n s : ℕ) (τ : ℝ) : Finset (Finset (Cube n)) :=
  (slice n s).filter fun A => ∃ h : ℕ, τ≤|((popular A h).card:ℝ)-full_mean n s h|

theorem centered_layer {n s : ℕ} (room : s≤Fintype.card (Cube n)) : full_failures n s=all_failures n s := by
  classical
  have d : (0:ℝ)<(slice n s).card := by rw [slice_card];exact_mod_cast Nat.choose_pos room
  have cnt (A : Finset (Cube n)) (hA : A∈slice n s) (h : ℕ) :
      ((popular A h).card:ℝ)=(punctured_layer A h:ℝ)+(if h≤ s then 1 else 0) := by
    rw [full_layer_count,(mem_powersetCard.mp hA).2]
    push_cast;rfl
  have mean (h : ℕ) : full_mean n s h=layer_mean n s h+(if h≤ s then 1 else 0) := by
    unfold full_mean layer_mean
    rw [sum_congr rfl (fun A hA => cnt A hA h),sum_add_distrib,add_div,sum_const,nsmul_eq_mul]
    field_simp [ne_of_gt d]
  funext τ
  ext A
  simp only [full_failures,all_failures,mem_filter]
  exact and_congr_right fun hA => exists_congr fun h => by rw [cnt A hA,mean,add_sub_add_right_eq_sub]

theorem original (s : ℕ→ℕ) {K ε : ℝ} (pos : 0<ε)
    (room : ∀ᶠ n in atTop,s n≤2^n) (size : ∀ᶠ n in atTop,(s n:ℝ)^2≤K*(2:ℝ)^n) :
    Tendsto (fun n => ((full_failures n (s n) (ε*(2:ℝ)^n)).card:ℝ)/((2^n).choose (s n):ℝ)) atTop (𝓝 0) := by
  have big : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have lim := (tendsto_const_nhds (x:=K)).div_atTop big
  have upper := Real.continuous_sqrt.continuousAt.tendsto.comp lim
  rw [Real.sqrt_zero] at upper
  have sparse : Tendsto (fun n => (s n:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · exact Eventually.of_forall fun n => by positivity
    filter_upwards [size] with n h
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^n by positivity)]
  have good := critical_limit s (K:=K) pos (by simpa [Cube] using room) (by simpa [Cube] using size)
    (by simpa [Cube] using sparse)
  apply good.congr'
  filter_upwards [room] with n ok
  rw [centered_layer (by simpa [Cube] using ok : s n≤Fintype.card (Cube n)),slice_card]
  simp [Cube]

theorem finite_rate {n s H : ℕ} (room : s≤2^n) {K ε : ℝ} (pos : 0<ε)
    (size : (s:ℝ)^2≤K*(2:ℝ)^n) (cut : K≤ε*H) :
    ((full_failures n s (ε*(2:ℝ)^n)).card:ℝ)/((2^n).choose s:ℝ)≤
      (H+1:ℕ)*K*s/(ε^2*(2:ℝ)^n) := by
  have ok : s≤Fintype.card (Cube n) := by simpa [Cube] using room
  rw [centered_layer ok]
  simpa [slice_card,Cube] using critical_rate ok pos (by simpa [Cube] using size) cut

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.full_mean
#print axioms Green51UniformSliceConcentration.full_layer_count
#print axioms Green51UniformSliceConcentration.full_failures
#print axioms Green51UniformSliceConcentration.centered_layer
#print axioms Green51UniformSliceConcentration.original
#print axioms Green51UniformSliceConcentration.finite_rate
