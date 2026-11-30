import Mathlib

/-! Logarithmic estimates for the central binomial and Gaussian exponents. -/

namespace Arxiv.«0911.2077».UpperHalf

/-- The entropy gap dominates the quartic scale after setting `a = 4 (p - 1/2)^2`. -/
theorem entropy_gap {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    a ^ 2 / 2 ≤ Real.log (1 - a) + a / (1 - a) := by
  let f := fun x : ℝ => Real.log (1 - x) + x / (1 - x) - x ^ 2 / 2
  have hmono : MonotoneOn f (Set.Icc 0 a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x / (1 - x) ^ 2 - x)
      (convex_Icc 0 a)
    · dsimp [f]
      fun_prop (disch := first | positivity | intro x hx; first | positivity | exact ne_of_gt (by linarith [hx.2] : 0 < 1 - x))
    · intro x hx
      have hxa := (interior_subset hx).2
      have h : 1 - x ≠ 0 := ne_of_gt (by linarith)
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hd := (((hsub.log h).add ((hasDerivAt_id x).div hsub h)).sub
        (((hasDerivAt_id x).pow 2).div_const 2))
      convert hd.hasDerivWithinAt (s := interior (Set.Icc 0 a)) using 1 <;>
        try rfl
      change _ = (0 - 1) / (1 - x) + (1 * (1 - x) - x * (0 - 1)) / (1 - x) ^ 2 - (2 : ℝ) * x ^ (2 - 1) * 1 / 2
      field_simp
      ring
    · intro x hx
      obtain ⟨hx₀,hxa⟩ := interior_subset hx
      have h : 0 < 1 - x := by linarith
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (sq_pos_of_pos h)).mpr
      have hb : (1 - x) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx₀ h.le]
      nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hb)]
  have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 a from ⟨le_rfl, ha⟩)
    (show a ∈ Set.Icc 0 a from ⟨ha, le_rfl⟩) ha
  simpa [f] using h

/-- Absorb the small factor near `p = 1` uniformly over the whole upper half. -/
theorem endpoint_loss {a : ℝ} (ha : a < 1) :
    -1 ≤ 2 * Real.log (1 - a) + a / (1 - a) := by
  have h : 0 < 1 - a := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1 - a)⁻¹ / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_inv] at hl
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have he : a / (1 - a) = (1 - a)⁻¹ - 1 := by field_simp; ring
  rw [he]
  linarith

theorem gaussian_lt_atom_scale {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (k : ℕ) (hk : 0 < k)
    (hgap : 1 + Real.log (8 * (2 * (k : ℝ) + 1)) < ((k : ℝ) - 1) * a ^ 2 / 2) :
    8 * (2 * (k : ℝ) + 1) * Real.exp (-(k : ℝ) * a / (1 - a)) < (1 - a) ^ (k + 1) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < 1 - a := by linarith
  have hm := mul_le_mul_of_nonneg_left (entropy_gap ha ha') (sub_nonneg.mpr hk')
  have he := endpoint_loss ha'
  apply Real.log_lt_log_iff (by positivity) (by positivity) |>.mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  push_cast
  have hs : -(k : ℝ) * a / (1 - a) = -(k : ℝ) * (a / (1 - a)) := by ring
  rw [hs]
  linarith only [hgap, hm, he]

/-- At the cube-root scale the entropy gain dominates the Wallis prefactor and the change
of variables in the Gaussian derivative. -/
theorem slope_exponent (k : ℕ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1 / 4)
    (hk : 4 + 17 * d < 16 * (k : ℝ) * d ^ 3) :
    (1 + 1 / (2 * (k : ℝ))) * (1 + 2 * d) ^ 2 * Real.exp (-2 * (k : ℝ) * (4 * d ^ 2) / (1 - 4 * d ^ 2)) <
      (1 - 4 * d ^ 2) ^ (2 * k + 3) := by
  let a := 4 * d ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 / 4 := by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) hd.le]
  have hpos : 0 < 1 - a := by linarith
  have hk₀ : 0 < (k : ℝ) := by
    by_contra! h; have he := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hd.le 3)
    linarith only [he,hk,hd]
  have hc : 1 / (2 * (k : ℝ)) ≤ d ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg d)
    have hh := mul_nonneg hk₀.le h
    linarith only [hk,hh,hd]
  have hl₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * (k : ℝ)))
  have hl₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * d)
  have hl₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl₃
  have hi : (1 - a)⁻¹ - 1 = a / (1 - a) := by field_simp; ring
  rw [hi] at hl₃
  have hbound : a / (1 - a) ≤ 16 * d ^ 2 / 3 := by
    apply (div_le_iff₀ hpos).mpr
    have hh := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr ha')
    dsimp [a] at hh ⊢
    linarith only [hh]
  have hg := mul_le_mul_of_nonneg_left (entropy_gap ha (by linarith : a < 1)) hk₀.le
  have hkd := mul_lt_mul_of_pos_right hk hd
  change _ * Real.exp (-2 * (k : ℝ) * a / (1 - a)) < (1 - a) ^ (2 * k + 3)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_pow]
  push_cast
  have hz : -2 * (k : ℝ) * a / (1 - a) = -2 * (k : ℝ) * (a / (1 - a)) := by ring
  rw [hz]
  have he : a ^ 2 = 16 * d ^ 4 := by dsimp [a]; ring
  rw [he] at hg
  linarith only [hc,hl₁,hl₂,hl₃,hbound,hg,hkd,hd]

#print axioms Arxiv.«0911.2077».UpperHalf.entropy_gap
#print axioms Arxiv.«0911.2077».UpperHalf.endpoint_loss
#print axioms Arxiv.«0911.2077».UpperHalf.gaussian_lt_atom_scale
#print axioms Arxiv.«0911.2077».UpperHalf.slope_exponent

end Arxiv.«0911.2077».UpperHalf
