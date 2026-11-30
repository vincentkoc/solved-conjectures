import Green53MesoscopicCodimension

/-! # Unrounded fixed-radius thresholds and a three-chart example -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical

theorem fixed_phase {K d s : ℕ} (enough : 3≤ s)
    (phase : (2:ℝ)^d*(((s:ℝ)+1)/2^s)^K<1) :
    Tendsto (fun n => fail_share K n (fun b => ∀ R,n+(s-1)<2*(R+1) →
      ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),d+1≤n-radius_dimension b c R T)) atTop (𝓝 0) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) phase).const_mul ((4*2^(2^d):ℝ)^K)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) _ (by simpa using lim)
  filter_upwards [eventually_ge_atTop (d+1)] with n len
  apply le_trans _ (alphabet_rate K n d s)
  rw [failure_mass,failure_mass]
  apply mass_mono
  intro b no good
  apply no
  intro R rad c T
  have ok : dense_alphabet b d (s-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤ s)]; exact good
  have hi := dimension_ceiling (R:=R) ok (by omega) rad (by omega : d≤n) c T
  omega

theorem five_zero_example :
    Tendsto (fun n => fail_share 3 n (fun b => ∀ R,n+4<2*(R+1) →
      ∀ (c : Fin 3→Cube n) (T : Finset (Cube n)),8≤n-radius_dimension b c R T)) atTop (𝓝 0) :=
  fixed_phase (s:=5) (d:=7) (by decide) (by norm_num)

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.fixed_phase
#print axioms Green53GrowingRadiusCodimension.five_zero_example
