import Green53WideRadiusGeometry
import Green53LogRadiusLimits

/-! # Convergence in the wider window -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical

theorem exception_limit : Tendsto (fun n : ℕ => (1/2:ℝ)^(n/8)+((n:ℝ)+1)*(1/2:ℝ)^(n/2)) atTop (𝓝 0) := by
  have divgrow (j : ℕ) (pos : 0<j) : Tendsto (fun n : ℕ => n/j) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b*j,fun x hx => (Nat.le_div_iff_mul_le pos).mpr hx⟩)
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have small := half.comp (divgrow 8 (by decide))
  have linear := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have sum := ((linear.add half).const_mul 2).comp (divgrow 2 (by decide))
  apply squeeze_zero (fun n => by positivity) _ (by
    simpa only [Function.comp_apply,add_zero,mul_zero] using small.add sum)
  intro n
  apply add_le_add le_rfl
  have nn : (n:ℝ)+1≤2*((n/2:ℕ):ℝ)+2 := by exact_mod_cast (show n+1≤2*(n/2)+2 by omega)
  have h := mul_le_mul_of_nonneg_right nn (show 0≤(1/2:ℝ)^(n/2) by positivity)
  nlinarith only [h]

theorem section_frequency {K : ℕ} (hk : 2≤K) :
    Tendsto (fun n => fail_share K n section_geometry) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) (section_rate hk) exception_limit

theorem moving_radii {K : ℕ} (hk : 2≤K) (s R : ℕ→ℕ) (grow : Tendsto s atTop atTop)
    (rad : ∀ᶠ n in atTop,n+s n=2*(R n+1)) (schedule : ∀ᶠ n in atTop,section_scale K*2^((K-1)*s n)≤n)
    {ε : ℝ} (pos : 0<ε) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) →
      let ratio := ((n-radius_dimension b c (R n) T:ℕ):ℝ)/((K:ℝ)*s n)
      1-ε≤ratio ∧ ratio≤1)) atTop (𝓝 0) := by
  obtain ⟨N,small⟩ := eventually_atTop.mp ((tendsto_order.mp relative_bits).2 ε pos)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ (section_frequency hk)
  filter_upwards [rad,schedule,tendsto_atTop.mp grow (max 3 N)] with n eqn size large
  rw [failure_mass,failure_mass]
  apply mass_mono
  intro b no ok
  apply no
  intro c T few
  have hs := (le_max_left 3 N).trans large
  obtain ⟨lo,hi⟩ := ok (s n) (R n) hs eqn size c T few
  obtain ⟨low,high⟩ := budget_ratio (by omega : 0<K) hs _ lo hi
  exact ⟨(sub_le_sub_left (small (s n) ((le_max_right 3 N).trans large)).le 1).trans low,high⟩

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.exception_limit
#print axioms Green53SectionMaskCodimension.section_frequency
#print axioms Green53SectionMaskCodimension.moving_radii
