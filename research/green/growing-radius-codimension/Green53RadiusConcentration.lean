import Green53AdmissibleRadii

/-! # One exceptional set for all radii and all centres -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical

def uniform_geometry {K n : ℕ} (b : Fin K→Frame n) : Prop :=
  ∀ s R,3≤ s → n+s=2*(R+1) → radius_scale K*2^(K*s)≤n →
    ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),2*T.card<2^(n/4) →
      codimension_budget K s≤n-radius_dimension b c R T ∧ n-radius_dimension b c R T≤K*s

theorem uniform_rate {K : ℕ} (hk : 0<K) : ∀ᶠ n : ℕ in atTop,
    fail_share K n uniform_geometry≤(1/2:ℝ)^(n/8)+((n:ℝ)+1)*(1/2:ℝ)^(n/2) := by
  filter_upwards [typical_caps K] with n cap
  have prob : fail_share K n exact_caps≤(1/2:ℝ)^(n/8) := by
    have pos : (0:ℝ)<Fintype.card (Fin K→Frame n) := by exact_mod_cast Fintype.card_pos
    have realcap : ((univ.filter fun b : Fin K→Frame n => ¬exact_caps b).card:ℝ)*2^(n/8)≤
        Fintype.card (Fin K→Frame n) := by exact_mod_cast cap
    unfold fail_share
    rw [div_pow,one_pow,div_le_div_iff₀ pos (by positivity),one_mul]
    exact realcap
  have impl (b : Fin K→Frame n) (caps : exact_caps b) (good : all_alphabets b) : uniform_geometry b := by
    intro s R enough rad schedule c T few
    obtain ⟨ok,allow⟩ := scale_admission hk enough rad schedule
    exact codimension_window hk caps good ok rad allow c T few
  exact (combine_tests impl).trans (add_le_add prob (all_alphabets_rate hk n))

theorem radius_exceptions {K : ℕ} (hk : 0<K) :
    Tendsto (fun n => fail_share K n uniform_geometry) atTop (𝓝 0) := by
  have divgrow (j : ℕ) (pos : 0<j) : Tendsto (fun n : ℕ => n/j) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b*j,fun x hx => (Nat.le_div_iff_mul_le pos).mpr hx⟩)
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have small := half.comp (divgrow 8 (by decide))
  have linear := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have sum := ((linear.add half).const_mul 2).comp (divgrow 2 (by decide))
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ (by
    simpa only [Function.comp_apply,add_zero,mul_zero] using small.add sum)
  filter_upwards [uniform_rate hk] with n rate
  apply rate.trans
  apply add_le_add le_rfl
  have nn : (n:ℝ)+1≤2*((n/2:ℕ):ℝ)+2 := by exact_mod_cast (show n+1≤2*(n/2)+2 by omega)
  have h := mul_le_mul_of_nonneg_right nn (show 0≤(1/2:ℝ)^(n/2) by positivity)
  nlinarith only [h]

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.uniform_geometry
#print axioms Green53GrowingRadiusCodimension.uniform_rate
#print axioms Green53GrowingRadiusCodimension.radius_exceptions
