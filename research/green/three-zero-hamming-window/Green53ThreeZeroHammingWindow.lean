import Green53UniformPairGeometry

/-! # The codimension jump above the median in odd dimension -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical

theorem simultaneous_rate {k : ℕ} (three : 2≤k) : ∀ᶠ n : ℕ in atTop,
    fail_share (k+1) n two_dimensions ≤ (1/2:ℝ)^(n/8)+(4*2^(2^k):ℝ)^(k+1)*(1/2:ℝ)^n+
      ((k+1:ℝ)*4^k*2^k*2^(k+1))*((1+1/(2:ℝ)^k)^(k+1)/2)^(n/(k+1)) := by
  classical
  filter_upwards [typical_caps (k+1),eventually_ge_atTop (max (k+1) (cap_scale (k+1)))] with n cap len
  have large := (le_max_left ..).trans len
  have deep := (le_max_right ..).trans len
  have scale : 0<cap_scale (k+1) := by
    unfold cap_scale Green53BasisHoles.hole_scale
    positivity
  have one : 1≤n/cap_scale (k+1) := (Nat.le_div_iff_mul_le scale).mpr (by simpa using deep)
  have prob : fail_share (k+1) n exact_caps≤(1/2:ℝ)^(n/8) := by
    have pos : (0:ℝ)<Fintype.card (Fin (k+1)→Frame n) := by exact_mod_cast Fintype.card_pos
    have realcap : ((univ.filter fun b : Fin (k+1)→Frame n => ¬exact_caps b).card:ℝ)*2^(n/8)≤
        Fintype.card (Fin (k+1)→Frame n) := by exact_mod_cast cap
    unfold fail_share
    rw [div_pow,one_pow,div_le_div_iff₀ pos (by positivity),one_mul]
    exact realcap
  have tests := combine_tests (P:=fun b : Fin (k+1)→Frame n => exact_caps b ∧ majority_columns b k)
    (Q:=sparse_section) (A:=two_dimensions) (by
      intro b good count odd c T small
      exact ⟨parity_flat b good.1 odd (by omega) (by omega) count c T small,
        dimension_upper good.2 (by omega) (by omega) c T⟩)
  have both := combine_tests (P:=@exact_caps (k+1) n) (Q:=fun b => majority_columns b k)
    (A:=fun b => exact_caps b ∧ majority_columns b k) (fun _ hp hq => ⟨hp,hq⟩)
  exact tests.trans (add_le_add (both.trans (add_le_add prob (upper_fraction k n)))
    (parity_fraction three (by omega)))

theorem three_zeros (K : ℕ) (three : 3≤K) :
    Tendsto (fun n => fail_share K n (fun b => n%2=1 → ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → n-(K+1)≤radius_dimension b c ((n+1)/2) T ∧
        radius_dimension b c ((n+1)/2) T≤n-K)) atTop (𝓝 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  have low : 2≤k := by omega
  have divgrow (j : ℕ) (pos : 0<j) : Tendsto (fun n : ℕ => n/j) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b*j,fun x hx => (Nat.le_div_iff_mul_le pos).mpr hx⟩)
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have small := half.comp (divgrow 8 (by decide))
  have mid := half.const_mul ((4*2^(2^k):ℝ)^(k+1))
  have pow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0≤(1+1/(2:ℝ)^k)^(k+1)/2)
    ((div_lt_one (by norm_num)).mpr (alphabet_decay low))).comp (divgrow (k+1) (by omega))
  have last := pow.const_mul ((k+1:ℝ)*4^k*2^k*2^(k+1))
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fail_share; positivity) (simultaneous_rate low)
  simpa only [Function.comp_apply,add_zero,mul_zero] using (small.add mid).add last

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.simultaneous_rate
#print axioms Green53ThreeZeroHammingWindow.three_zeros
