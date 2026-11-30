import Mathlib

/-! Derivatives of the binomial prefix and of the Gaussian approximation in the bias parameter. -/

open ProbabilityTheory MeasureTheory Finset

namespace Arxiv.«0911.2077».UpperHalf

noncomputable def binomialPrefix (n j : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ range j, (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- The central lower-tail polynomial decreases at an explicit rate as the bias increases. -/
theorem prefix_derivative (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    HasDerivAt (binomialPrefix n j) (-(j : ℝ) * (n.choose j : ℝ) * p ^ (j - 1) * (1 - p) ^ (n - j)) p := by
  induction j with
  | zero =>
    have h : binomialPrefix n 0 = fun _ => (0 : ℝ) := by funext; simp [binomialPrefix]
    rw [h]; simpa using (hasDerivAt_const p (0 : ℝ))
  | succ j ih =>
    have hsub := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    have hterm := ((((hasDerivAt_id p).pow j).const_mul (n.choose j : ℝ)).mul (hsub.pow (n - j)))
    have hrec := Nat.choose_succ_right_eq n j
    have hrec' : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast hrec
    have hfun : binomialPrefix n (j + 1) = fun x => binomialPrefix n j x +
        (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by funext; simp [binomialPrefix, sum_range_succ]
    rw [hfun]
    convert (ih (by omega)).add hterm using 1 <;> try rfl
    simp only [Pi.pow_apply, id_eq, Pi.sub_apply, Nat.cast_succ, Nat.add_one_sub_one]
    rw [show n - j - 1 = n - (j + 1) by omega]
    linear_combination - (p ^ j * (1 - p) ^ (n - (j + 1))) * hrec'

/-- The prefix is the actual probability excluded by the source event. -/
theorem prefix_eq_missing (k : ℕ) (p : unitInterval) :
    binomialPrefix (2 * k) k p =
      1 - (binomial (2 * k) p).real (Set.Icc k (2 * k)) := by
  let μ := binomial (2 * k) p
  have hs := ae_le_of_hasLaw_binomial (X := id) (p := p) (n := 2 * k) HasLaw.id
  have hset : (↑(range k) : Set ℕ) =ᵐ[μ] (Set.Icc k (2 * k))ᶜ := by
    filter_upwards [hs] with b hb
    apply propext
    change b ∈ (↑(range k) : Set ℕ) ↔ b ∉ Set.Icc k (2 * k)
    simp only [mem_coe, mem_range, Set.mem_Icc, not_and]
    change b ≤ 2 * k at hb
    omega
  change _ = 1 - μ.real _
  calc
    _ = ∑ b ∈ range k, μ.real {b} := by simp only [μ, binomialPrefix, binomial_real_singleton]
    _ = μ.real (↑(range k) : Set ℕ) := sum_measureReal_singleton _
    _ = μ.real (Set.Icc k (2 * k))ᶜ := measureReal_congr hset
    _ = _ := probReal_compl_eq_one_sub (by measurability)

noncomputable def score (k : ℕ) (p : ℝ) : ℝ :=
  (1 / 2 - p) * Real.sqrt (2 * (k : ℝ)) / Real.sqrt (p * (1 - p))

theorem normal_cdf_derivative (z : ℝ) :
    HasDerivAt (fun x => cdf (gaussianReal 0 1) x) (gaussianPDFReal 0 1 z) z := by
  let f := gaussianPDFReal 0 1
  have hi := integrable_gaussianPDFReal 0 1
  have hf : Continuous f := by unfold f; rw [gaussianPDFReal_def]; fun_prop
  have hfun (x : ℝ) : cdf (gaussianReal 0 1) x =
      (∫ t in Set.Iic 0, f t) + ∫ t in (0 : ℝ)..x, f t := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (fun t => gaussianPDFReal_nonneg _ _ _))]
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    change _ = (∫ t in Set.Iic 0, f t) + ((∫ t in Set.Iic x, f t) - _)
    abel
  simp_rw [hfun]
  exact (hf.integral_hasStrictDerivAt 0 z).hasDerivAt.const_add _

theorem score_derivative (k : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    HasDerivAt (score k) (-Real.sqrt (2 * (k : ℝ)) / (4 * (Real.sqrt (p * (1 - p))) ^ 3)) p := by
  have hv : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hq)
  have hs := Real.sqrt_pos.mpr hv
  have he := Real.sq_sqrt hv.le
  have hn := ((hasDerivAt_const p (1 / 2 : ℝ)).sub (hasDerivAt_id p)).mul_const
    (Real.sqrt (2 * (k : ℝ)))
  have hv' := (hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
  have hd := hn.div (hv'.sqrt hv.ne') hs.ne'
  convert hd using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * Real.sqrt (2 * (k : ℝ))) he]

noncomputable def normalSlope (k : ℕ) (p : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (score k p) * Real.sqrt (2 * (k : ℝ)) / (4 * (Real.sqrt (p * (1 - p))) ^ 3)

theorem gaussian_slope_squared (k : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (normalSlope k p) ^ 2 * (16 * Real.pi * (p * (1 - p)) ^ 3) =
      (k : ℝ) * Real.exp (-(score k p) ^ 2) := by
  have hv : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp')
  have hv₂ := Real.sq_sqrt hv.le
  have hπ := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hk := Real.sq_sqrt (show 0 ≤ 2 * (k : ℝ) by positivity)
  have hπ' : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hv' := Real.sqrt_pos.mpr hv
  unfold normalSlope
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_pow, mul_pow, inv_pow]
  rw [show (Real.sqrt (p * (1 - p)) ^ 3) ^ 2 = (Real.sqrt (p * (1 - p)) ^ 2) ^ 3 by ring, hv₂, hπ, hk,
    ← Real.exp_nat_mul]
  have he : (2 : ℝ) * (-(score k p) ^ 2 / 2) = -(score k p) ^ 2 := by ring
  norm_num only [Nat.cast_ofNat]
  rw [he]
  field_simp [hp.ne', (sub_pos.mpr hp').ne', Real.pi_ne_zero]

theorem score_square (k : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (score k p) ^ 2 = 2 * (k : ℝ) * (4 * (p - 1 / 2) ^ 2) / (1 - 4 * (p - 1 / 2) ^ 2) := by
  have hv := mul_pos hp (sub_pos.mpr hp')
  unfold score
  rw [div_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by positivity),
    show 1 - 4 * (p - 1 / 2) ^ 2 = 4 * (p * (1 - p)) by ring]
  field_simp
  ring

#print axioms Arxiv.«0911.2077».UpperHalf.prefix_derivative
#print axioms Arxiv.«0911.2077».UpperHalf.prefix_eq_missing
#print axioms Arxiv.«0911.2077».UpperHalf.normal_cdf_derivative
#print axioms Arxiv.«0911.2077».UpperHalf.score_derivative
#print axioms Arxiv.«0911.2077».UpperHalf.gaussian_slope_squared
#print axioms Arxiv.«0911.2077».UpperHalf.score_square

end Arxiv.«0911.2077».UpperHalf
