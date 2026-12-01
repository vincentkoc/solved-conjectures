import TelgarskyExponentSeparation

/-! Separating two fixed positive cubic bias levels makes the far binomial tail negligible. -/

set_option pp.fullNames true

open Filter Topology ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem cubic_endpoint_margin {A t γ : ℝ} (hA : 0 < A) (ht : 1 < t) (hγ : 0 < γ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k : ℕ, (k : ℝ) * d ^ 3 = A →
      binomialPrefix (2 * k) k (1 / 2 + t * d) <
        (1 - Real.exp (-γ * d)) * cdf (gaussianReal 0 1) (score k (1 / 2 + d)) := by
  let C := 4 * A * t ^ 2
  have ht₀ : 0 < t := by linarith
  have hC : 4 * A < C := by
    dsimp [C]
    nlinarith only [mul_lt_mul_of_pos_left
      (show 1 < t ^ 2 by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)])
      (show 0 < 4 * A by positivity)]
  obtain ⟨R,hR,hRC⟩ := exists_between hC
  let D := (Real.sqrt (2 * Real.pi))⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (2 * t) by positivity),
    gaussian_exponent_window hA hR, separated_exponent_margin hRC hγ hD] with d hd hg he k hk
  have hd₀ := hd.1
  have hsmall := (lt_div_iff₀ (show 0 < 2 * t by positivity)).mp hd.2
  have hu : 1 / 2 + t * d < 1 := by linarith
  have hd₁ : 1 / 2 + d < 1 := by nlinarith only [hsmall, mul_pos (sub_pos.mpr ht) hd₀]
  let z := score k (1 / 2 + d)
  have hz : z ≤ 0 := by
    dsimp [z,score]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hez : d * z ^ 2 = 8 * A / (1 - 4 * d ^ 2) := by
    dsimp only [z]
    rw [score_square k (by linarith) hd₁,show (1 / 2 : ℝ) + d - 1 / 2 = d by ring,← hk]
    ring
  have hz' := hg z hz hez
  have hgauss : D * Real.exp (-R / d) ≤ cdf (gaussianReal 0 1) z := by
    apply le_trans _ (gaussian_unit_lower hz)
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hd₀).mpr
    linarith
  have hw : 0 ≤ 1 - Real.exp (-γ * d) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hγ hd₀])
  apply lt_of_le_of_lt _ (he.trans_le (mul_le_mul_of_nonneg_left hgauss hw))
  apply (upper_bias_prefix_bound k (p := 1 / 2 + t * d) (by nlinarith [mul_pos ht₀ hd₀]) hu.le).trans
  have hbase : 0 ≤ 4 * ((1 / 2 + t * d) * (1 - (1 / 2 + t * d))) := by
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le))
  have hbin : 4 * ((1 / 2 + t * d) * (1 - (1 / 2 + t * d))) ≤ Real.exp (-4 * (t * d)^2) :=
    (show 4 * ((1 / 2 + t * d) * (1 - (1 / 2 + t * d))) = -4 * (t * d)^2 + 1 by ring) ▸
      Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp (-4 * (t * d)^2))^k := pow_le_pow_left₀ hbase hbin _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [C]
      rw [← hk]
      field_simp

#print axioms Arxiv.«0911.2077».UpperHalf.cubic_endpoint_margin

end Arxiv.«0911.2077».UpperHalf
