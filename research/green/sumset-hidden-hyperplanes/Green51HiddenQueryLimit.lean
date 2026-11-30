import Green51PhysicalQueryCutoffs
import Green51ConditionalRelativeFlats

/-! # Sampling limits for a single surviving hyperplane in the sumset -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Filter Finset Real Green53BasisHoles Green51FlatMultiplicityLaw Green51OmissionHyperplaneWindow Green51GrowingOmissionLaw Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology Classical

theorem gain_hyperplane : gain 1=log 2 := by
  have e : clear 1=(2:ℝ)⁻¹ := by norm_num [clear]
  rw [gain,e,log_inv,neg_neg]

theorem close_limit (p : ℕ → Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) {x t δ : ℝ} (tp : 0< t) (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget 1 n)) atTop (𝓝 t)) :
    Tendsto (fun n => closeMass n (h n) (p n) δ) atTop (𝓝 (normalCDF (-t-x))) := by
  have lp : 0< log 2 := log_pos (by norm_num)
  have scaled (c : ℝ) : Tendsto (fun n => ((h n:ℝ)*log 2+c)/sqrt (flatTarget 1 n)) atTop (𝓝 (t*log 2)) := by
    have tiny : Tendsto (fun n => c/sqrt (flatTarget 1 n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (target_grows (by decide : 0<1)))
    convert (samples.mul_const (log 2)).add tiny using 1
    · ext n;ring
    · ring
  have shift (c : ℝ) : Tendsto (fun n => tail n 1 (p n) ((h n:ℝ)*log 2+c)) atTop (𝓝 (normalCDF (-t-x))) := by
    have L := positive_tail (by decide : 0<1) p (mul_pos tp lp) center _ (scaled c)
    rw [gain_hyperplane,neg_div,mul_div_cancel_right₀ t lp.ne'] at L
    exact L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift _) (shift _)
    (Eventually.of_forall fun n => (query_sandwich n (h n) (p n) dp dl).1)
    (Eventually.of_forall fun n => (query_sandwich n (h n) (p n) dp dl).2)

noncomputable def farMass (n h : ℕ) (p δ : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  0< contained 1 A ∧ δ< distance h A)

theorem far_partition (n h : ℕ) (p δ : ℝ) : farMass n h p δ + closeMass n h p δ = present n 1 p := by
  unfold farMass closeMass present prob
  rw [←expect_add]
  apply expect_congr_on
  intro A _
  by_cases hz : 0< contained 1 A <;> by_cases hd : δ< distance h A <;> simp [hz,hd,le_of_not_gt,not_le_of_gt]

theorem conditional_detection (p : ℕ → Set.Icc (0:ℝ) 1) (h : ℕ → ℕ) {x t δ : ℝ} (tp : 0< t) (dp : 0<δ) (dl : δ<1)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x))
    (samples : Tendsto (fun n => (h n:ℝ)/sqrt (flatTarget 1 n)) atTop (𝓝 t)) :
    Tendsto (fun n => farMass n (h n) (p n) δ/present n 1 (p n)) atTop (𝓝 (1-normalCDF (-t-x)/normalCDF (-x))) := by
  have occ : Tendsto (fun n => present n 1 (p n)) atTop (𝓝 (normalCDF (-x))) := by
    apply (gaussian_readout (by decide : 0<1) p center).congr'
    exact Eventually.of_forall fun n => (present_eq (by omega : 1< n+2) (p n)).symm
  have q := (occ.sub (close_limit p h tp dp dl center samples)).div occ (Green51AffineCountConcentration.cdf_positive (-x)).ne'
  rw [sub_div,div_self (Green51AffineCountConcentration.cdf_positive (-x)).ne'] at q
  exact q.congr' (Eventually.of_forall fun n => by
    have e := far_partition n (h n) (p n) δ
    change (present n 1 (p n)-closeMass n (h n) (p n) δ)/present n 1 (p n)=_
    rw [show present n 1 (p n)-closeMass n (h n) (p n) δ=farMass n (h n) (p n) δ by linarith])

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.gain_hyperplane
#print axioms Green51HiddenFlatSampling.close_limit
#print axioms Green51HiddenFlatSampling.far_partition
#print axioms Green51HiddenFlatSampling.conditional_detection
