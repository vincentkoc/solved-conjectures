import Green53RelativeRelationWindows

/-! # Codimension for every growing sublinear excess above the median -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

theorem scaled_schedule (s : ℕ→ℕ) (small : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 0)) (C : ℕ) :
    ∀ᶠ n in atTop,C*s n≤n := by
  have scale : (0:ℝ)<(C:ℝ)+1 := by positivity
  filter_upwards [(tendsto_order.mp small).2 (1/((C:ℝ)+1)) (by positivity),eventually_gt_atTop 0] with n h hn
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have enough := (div_lt_div_iff₀ pos scale).mp h
  exact_mod_cast (by nlinarith only [enough,(show (0:ℝ) ≤ (s n:ℝ) by positivity)] : (C:ℝ)*(s n:ℝ)≤(n:ℝ))

theorem sublinear_radius_law {K : ℕ} (hk : 0<K) (s R : ℕ→ℕ) (grow : Tendsto s atTop atTop)
    (small : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 0)) (rad : ∀ᶠ n in atTop,n+s n=2*(R n+1))
    {ε : ℝ} (pos : 0<ε) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) →
      let ratio := ((n-radius_dimension b c (R n) T:ℕ):ℝ)/((K:ℝ)*s n)
      1-ε≤ratio ∧ ratio≤1)) atTop (𝓝 0) := by
  obtain ⟨h,_,freq⟩ := uniform_precision hk pos
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ freq
  filter_upwards [rad,scaled_schedule s small (relation_scale K h),tendsto_atTop.mp grow ((h+1)^2)] with n eqn size large
  rw [failure_mass,failure_mass]
  exact mass_mono fun b no ok => no (ok (s n) (R n) large eqn size)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.scaled_schedule
#print axioms Green53SyndromeRelationSampling.sublinear_radius_law
