import Green53LinearWindowCodimension

/-! # Uniform relative precision in a positive fraction of the dimension -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

def relative_window {K n : ℕ} (h : ℕ) (ε : ℝ) (b : Fin K→Frame n) : Prop :=
  ∀ s R,(h+1)^2≤ s → n+s=2*(R+1) → relation_scale K h*s≤n →
    ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),2*T.card<2^(n/4) →
      let ratio := ((n-radius_dimension b c R T:ℕ):ℝ)/((K:ℝ)*s)
      1-ε≤ratio ∧ ratio≤1

theorem relative_target {K h s D : ℕ} {ε : ℝ} (hk : 0<K) (hh : 16≤h) (hs : (h+1)^2≤ s)
    (precision : 14≤ε*h) (lo : quotient_target K h s≤D) (hi : D≤K*s) :
    1-ε≤(D:ℝ)/((K:ℝ)*s) ∧ (D:ℝ)/((K:ℝ)*s)≤1 := by
  have zero : 0< s := (show 0<(h+1)^2 by positivity).trans_le hs
  let b := block_unit h s
  have hle : h≤ s := by nlinarith only [hs,Nat.zero_le (h*h)]
  have unit : h*b≤2*s := by
    dsimp [b,block_unit]; nlinarith only [Nat.div_mul_le_self s h,hle]
  have realunit : (h:ℝ)*b≤2*s := by exact_mod_cast unit
  have prec : 7*(b:ℝ)≤ε*s := by
    have up := mul_le_mul_of_nonneg_right precision (Nat.cast_nonneg s)
    have hr : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [up,realunit]
  obtain ⟨less,_⟩ := word_budget_positive hk hh hs
  change 7*b<s at less
  have low : (K:ℝ)*((s:ℝ)-7*b)≤D := by
    have u : ((K*(s-7*b):ℕ):ℝ)≤D := by exact_mod_cast lo
    simpa only [Nat.cast_mul,Nat.cast_sub less.le,Nat.cast_ofNat] using u
  have high : (D:ℝ)≤(K:ℝ)*s := by exact_mod_cast hi
  have pos : (0:ℝ)<(K:ℝ)*s := mul_pos (by exact_mod_cast hk) (by exact_mod_cast zero)
  refine ⟨(le_div_iff₀ pos).mpr ?_,(div_le_one pos).mpr high⟩
  nlinarith only [low,mul_le_mul_of_nonneg_left prec (Nat.cast_nonneg K)]

theorem uniform_precision {K : ℕ} (hk : 0<K) {ε : ℝ} (pos : 0<ε) :
    ∃ h≥16,Tendsto (fun n => fail_share K n (relative_window h ε)) atTop (𝓝 0) := by
  obtain ⟨j,large⟩ := exists_nat_gt (14/ε)
  let h := max 16 j
  have hh : 16≤h := le_max_left ..
  have real : (j:ℝ)≤h := by exact_mod_cast le_max_right 16 j
  have prec : 14≤ε*h := by linarith only [(div_lt_iff₀ pos).mp large,mul_le_mul_of_nonneg_left real pos.le]
  refine ⟨h,hh,squeeze_zero (fun n => by unfold fail_share; positivity) (fun n => ?_) (window_frequency hk hh)⟩
  rw [failure_mass,failure_mass]
  apply mass_mono
  intro b no ok
  apply no
  intro s R hs rad size c T few
  obtain ⟨lo,hi⟩ := ok s R hs rad size c T few
  exact relative_target hk hh hs prec lo hi

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.relative_window
#print axioms Green53SyndromeRelationSampling.relative_target
#print axioms Green53SyndromeRelationSampling.uniform_precision
