import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A centered polynomial approximation to the logarithm on a positive interval. -/

open Finset

namespace MultivariableMahlerMeasure.Quantitative

noncomputable def logApprox (k : ℕ) (c y : ℝ) : ℝ :=
  Real.log c - ∑ j ∈ range k, (1-y/c)^(j+1) / (j+1)

theorem centered_log_error (k : ℕ) {a b y : ℝ} (ha : 0<a) (hay : a≤y) (hyb : y≤b) :
    |Real.log y - logApprox k ((a+b)/2) y| ≤
      ((b-a)/(b+a))^(k+1) / (1-(b-a)/(b+a)) := by
  let c := (a+b)/2
  let ρ := (b-a)/(b+a)
  have hab : a ≤ b := hay.trans hyb
  have hc : 0<c := by dsimp [c]; linarith
  have den : 0<b+a := by linarith
  have hr : ρ<1 := (div_lt_one den).mpr (by linarith)
  have hbound : |1-y/c| ≤ ρ := by
    have he : 1-y/c = (b+a-2*y)/(b+a) := by
      dsimp [c]
      rw [add_comm a b]
      field_simp
    rw [he, abs_div, abs_of_pos den]
    apply (div_le_div_iff_of_pos_right den).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Real.abs_log_sub_add_sum_range_le (hbound.trans_lt hr) k
  have he : 1-(1-y/c)=y/c := by ring
  rw [he, Real.log_div (ha.trans_le hay).ne' hc.ne'] at h
  calc
    |Real.log y - logApprox k c y| = |(∑ j ∈ range k, (1-y/c)^(j+1)/(j+1)) +
        (Real.log y - Real.log c)| := by unfold logApprox; ring_nf
    _ ≤ _ := h
    _ ≤ ρ^(k+1)/(1-ρ) := by
      exact div_le_div₀ (pow_nonneg (abs_nonneg _ |>.trans hbound) _) (pow_le_pow_left₀
        (abs_nonneg _) hbound _) (sub_pos.mpr hr) (sub_le_sub_left hbound 1)

#print axioms MultivariableMahlerMeasure.Quantitative.centered_log_error

end MultivariableMahlerMeasure.Quantitative
