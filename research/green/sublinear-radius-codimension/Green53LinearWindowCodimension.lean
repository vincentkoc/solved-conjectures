import Green53ShortRelationWindow
import Green53WideRadiusFrequencies

/-! # Largest affine sections after deleting above-median balls -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

def linear_window {K n : ℕ} (h : ℕ) (b : Fin K→Frame n) : Prop :=
  ∀ s R,(h+1)^2≤ s → n+s=2*(R+1) → relation_scale K h*s≤n →
    ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),2*T.card<2^(n/4) →
      quotient_target K h s≤n-radius_dimension b c R T ∧ n-radius_dimension b c R T≤K*s

theorem window_rate {K h : ℕ} (hk : 0<K) (hh : 16≤h) : ∀ᶠ n : ℕ in atTop,
    fail_share K n (linear_window h)≤(1/2:ℝ)^(n/8)+((n:ℝ)+1)*(1/2:ℝ)^n := by
  filter_upwards [cap_failure K] with n cap
  have impl (b : Fin K→Frame n) (caps : exact_caps b) (good : all_relations h b) : linear_window h b := by
    intro s R hs rad sch c T few
    obtain ⟨sc,space,_⟩ := admit_relations hk hh hs sch
    have hi : 0< s := (show 0<(h+1)^2 by positivity).trans_le hs
    have pos := (word_budget_positive hk hh hs).2
    have upper := word_dimension (R:=R) (good s hs sch) (by omega) (by omega) c T
    have lower := forced_dimension caps (sc.trans (Nat.div_le_self ..)) rad.ge
      (by omega : R≤n/2+n/cap_scale K) c T few
    omega
  exact (combine_tests impl).trans (add_le_add cap (relations_exception hk hh n))

theorem window_frequency {K h : ℕ} (hk : 0<K) (hh : 16≤h) :
    Tendsto (fun n => fail_share K n (linear_window h)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ exception_limit
  filter_upwards [window_rate hk hh] with n rate
  apply rate.trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (Nat.div_le_self n 2))
    (show 0≤(n:ℝ)+1 by positivity)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.linear_window
#print axioms Green53SyndromeRelationSampling.window_rate
#print axioms Green53SyndromeRelationSampling.window_frequency
