import TelgarskyTailMarginTransfer
import TelgarskyUniformCubicSlopes

/-! The uncorrected central binomial tail strictly exceeds its Gaussian comparison throughout
every subcritical upper-half cubic window. -/

set_option pp.fullNames true

open ProbabilityTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

theorem cubic_anchor_valid {A : ℝ} (hA : 0 < A) (hcrit : A < 1 / 4) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k : ℕ, 0 < k → (k : ℝ) * d ^ 3 = A →
      ∀ p : unitInterval, 1 / 2 < (p : ℝ) → (p : ℝ) ≤ 1 / 2 + d →
        1 - cdf (gaussianReal 0 1) (score k p) <
          (binomial (2*k) p).real (Set.Icc k (2*k)) := by
  obtain ⟨t,γ,ht,hγ,hw⟩ := cubic_slope_parameters hA hcrit
  filter_upwards [hw, cubic_endpoint_margin hA ht hγ, self_mem_nhdsWithin (a := (0 : ℝ))]
    with d hd he hd₀ k hk hkd p hp hpd
  have hdpos : 0 < d := hd₀
  have ht₀ : 0 < t := by linarith
  have hdwide : d ≤ t*d := by nlinarith only [mul_pos (sub_pos.mpr ht) hdpos]
  let u : unitInterval := ⟨1 / 2 + d, by constructor <;> linarith [hd.1]⟩
  let v : unitInterval := ⟨1 / 2 + t*d, by constructor <;> nlinarith [hd.1, mul_pos ht₀ hdpos]⟩
  have huv : (u : ℝ) ≤ v := by change 1 / 2 + d ≤ 1 / 2 + t*d; linarith
  have hvalid := upper_tail_from_margin k hk u v (by change 1 / 2 < 1 / 2 + d; linarith)
    huv (by change 1 / 2 + t*d < 1; linarith [hd.1]) hγ.le (by
      intro x hx
      obtain ⟨hl,hr⟩ := hx
      change 1 / 2 + d ≤ x at hl
      change x ≤ 1 / 2 + t*d at hr
      apply hd.2 k hkd _ (by linarith) (by linarith)) (by
      change binomialPrefix (2*k) k (1 / 2+t*d) <
        (1 - Real.exp (-γ * (1 / 2 + d - 1 / 2))) * cdf (gaussianReal 0 1) (score k (1 / 2+d))
      simpa only [add_sub_cancel_left] using he k hkd)
  have hmono := scaled_gap_order k hk p u hp hpd (by
    change 1 / 2 + d < 1
    linarith [hd.1]) (γ := 0) le_rfl (by
      intro x hx
      obtain ⟨hl,hr⟩ := hx
      change x ≤ 1 / 2 + d at hr
      have h := hd.2 k hkd (x - 1 / 2) (by linarith) (by linarith)
      linarith)
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,prefix_eq_missing] at hmono
  linarith

/-- For every A below one quarter, all sufficiently large even sample sizes satisfy the
uncorrected central Slud inequality, strictly, for every positive upper-half bias in the window. -/
theorem cube_root_validity {A : ℝ} (hcrit : A < 1 / 4) :
    ∀ᶠ k : ℕ in atTop, ∀ p : unitInterval, 1 / 2 < (p : ℝ) →
      (k : ℝ) * ((p : ℝ) - 1 / 2) ^ 3 ≤ A →
        1 - cdf (gaussianReal 0 1) (score k p) <
          (binomial (2*k) p).real (Set.Icc k (2*k)) := by
  by_cases hA : 0 < A
  · let d := fun k : ℕ => (A / (k : ℝ)) ^ (3 : ℝ)⁻¹
    have hlim : Tendsto d atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hs := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
        have hx : Tendsto (fun k : ℕ => A / (k : ℝ)) atTop (𝓝 0) := by
          simpa only [one_div,mul_zero,div_eq_mul_inv,one_mul] using hs
        have hy := hx.rpow_const (p := (3 : ℝ)⁻¹) (Or.inr (by norm_num))
        simpa [d] using hy
      · filter_upwards [eventually_gt_atTop 0] with k hk
        exact Real.rpow_pos_of_pos (div_pos hA (by exact_mod_cast hk)) _
    filter_upwards [hlim.eventually (cubic_anchor_valid hA hcrit),eventually_gt_atTop 0] with k hv hk p hp ha
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
    have hc : (d k)^3 = A / (k : ℝ) := Real.rpow_inv_natCast_pow (div_nonneg hA.le hk₀.le) (by decide : 3 ≠ 0)
    have he : (k : ℝ) * (d k)^3 = A := by rw [hc]; field_simp
    apply hv k hk he p hp
    by_contra! h
    have hs : (d k)^3 < ((p : ℝ) - 1 / 2)^3 := by
      have hlt : d k < (p : ℝ) - 1 / 2 := by linarith
      gcongr
    linarith only [mul_lt_mul_of_pos_left hs hk₀,he,ha]
  · filter_upwards [eventually_gt_atTop 0] with k hk p hp ha
    have hpos := mul_pos (show 0 < (k : ℝ) by exact_mod_cast hk) (pow_pos (sub_pos.mpr hp) 3)
    linarith

#print axioms Arxiv.«0911.2077».UpperHalf.cube_root_validity

end Arxiv.«0911.2077».UpperHalf
