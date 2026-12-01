import TelgarskyPermissibleBias

/-! The central binomial atom makes the uncorrected tail comparison strict at one half. -/

set_option pp.fullNames true

open NNReal Finset Set ProbabilityTheory MeasureTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem standard_gaussian_half : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  let μ := gaussianReal 0 1
  have hneg : μ.map (fun x : ℝ => -x) = μ := by
    simpa only [μ,neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hsym : μ.real (Iic 0) = μ.real (Ici 0) := by
    calc
      _ = (μ.map (fun x : ℝ => -x)).real (Iic 0) := by rw [hneg]
      _ = _ := by rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]; congr 1; ext x; simp
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have heq : μ.real (Ioi 0) = μ.real (Ici 0) := measureReal_congr Ioi_ae_eq_Ici
  have hc := probReal_compl_eq_one_sub (μ := μ) (s := Iic (0 : ℝ)) measurableSet_Iic
  rw [compl_Iic] at hc
  rw [cdf_eq_real]
  change μ.real (Iic 0) = 1 / 2
  linarith

theorem prefix_coefficients_lt_half (k : ℕ) :
    2 * (∑ i ∈ range k, (2*k).choose i) < 2^(2*k) := by
  let f := fun i => (2*k).choose i
  have hlow : (∑ i ∈ range k, f i) = ∑ i ∈ Ico (k+1) (2*k+1), f i := by
    calc
      _ = ∑ i ∈ range k, f (2*k-i) := by
        apply sum_congr rfl
        intro i hi
        exact (Nat.choose_symm (show i ≤ 2*k by have := mem_range.mp hi; omega)).symm
      _ = _ := by
        rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
        simp only [Nat.sub_zero,show 2*k+1-k = k+1 by omega]
  have ht := sum_range_add_sum_Ico f (show k+1 ≤ 2*k+1 by omega)
  rw [sum_range_succ,← hlow] at ht
  change _ = ∑ i ∈ range (2*k+1), (2*k).choose i at ht
  rw [Nat.sum_range_choose] at ht
  have hmid : 0 < f k := Nat.choose_pos (by omega)
  change 2 * (∑ i ∈ range k, f i) < 2^(2*k)
  omega

theorem gap_half_negative (k : ℕ) : tailGap k (1/2) < 0 := by
  have hpfx : binomialPrefix (2*k) k (1/2) =
      (∑ i ∈ range k, ((2*k).choose i : ℝ)) * (1/2 : ℝ)^(2*k) := by
    rw [binomialPrefix,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num,mul_assoc,←pow_add,
      Nat.add_sub_of_le (show i ≤ 2*k by have := mem_range.mp hi; omega)]
  have h : (2 : ℝ) * (∑ i ∈ range k, ((2*k).choose i : ℝ)) < 2^(2*k) := by
    exact_mod_cast prefix_coefficients_lt_half k
  rw [tailGap,hpfx,show score k (1/2) = 0 by simp [score],standard_gaussian_half]
  rw [one_div,inv_pow,←div_eq_mul_inv]
  have hden : (0 : ℝ) < 2^(2*k) := by positivity
  have hhalf : (∑ i ∈ range k, ((2*k).choose i : ℝ))/(2:ℝ)^(2*k) < 1/2 := by
    apply (div_lt_iff₀ hden).mpr
    linarith
  linarith

#print axioms Arxiv.«0911.2077».UpperHalf.gap_half_negative

end Arxiv.«0911.2077».UpperHalf
