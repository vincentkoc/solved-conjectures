import TelgarskyEntropyEstimates

/-! The entropy gain has an upper estimate with the same leading coefficient as its lower bound. -/

set_option pp.fullNames true

namespace Arxiv.«0911.2077».UpperHalf

theorem log_one_add_quadratic_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f := fun u : ℝ => Real.log (1 + u) - u + u ^ 2 / 2
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => u ^ 2 / (1 + u)) (convex_Ici 0)
    · dsimp [f]
      fun_prop (disch := first | positivity | intro u hu; first | positivity | exact ne_of_gt (by linarith [show 0 ≤ u from hu] : 0 < 1 + u))
    · intro u hu
      have h := show 0 ≤ u from interior_subset hu
      have hne : 1 + u ≠ 0 := by positivity
      have hd := ((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hne).sub
        (hasDerivAt_id u)).add (((hasDerivAt_id u).pow 2).div_const 2)
      convert hd.hasDerivWithinAt (s := interior (Set.Ici 0)) using 1 <;> try rfl
      change _ = (0 + 1) / (1 + u) - 1 + 2 * u ^ (2 - 1) * 1 / 2
      field_simp
      ring
    · intro u hu
      have h := show 0 ≤ u from interior_subset hu
      positivity
  have h := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show x ∈ Set.Ici 0 from hx) hx
  simp [f] at h
  linarith

theorem entropy_gap_upper {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    Real.log (1 - a) + a / (1 - a) ≤ a ^ 2 / (2 * (1 - a) ^ 2) := by
  have hp : 0 < 1 - a := by linarith
  have he : 1 + a / (1 - a) = (1 - a)⁻¹ := by field_simp; ring
  have h := log_one_add_quadratic_lower (div_nonneg ha hp.le)
  rw [he, Real.log_inv] at h
  rw [show a ^ 2 / (2 * (1 - a) ^ 2) = (a / (1 - a)) ^ 2 / 2 by field_simp]
  linarith

/-- The log of the slope ratio drops by at least `γd` in the stated finite window. -/
theorem slope_log_margin {k d γ : ℝ} (hk : 0 ≤ k) (hd : 0 < d) (hu : d < 1 / 2)
    (hm : 8 * k * d ^ 3 / (1 - 4 * d ^ 2) ^ 2 + γ ≤ 2 / (1 + 2 * d)) :
    k * (Real.log (1 - 4 * d ^ 2) + (4 * d ^ 2) / (1 - 4 * d ^ 2)) -
      Real.log (1 + 2 * d) ≤ -γ * d := by
  have ha : 4 * d ^ 2 < 1 := by nlinarith [mul_pos (show 0 < 1 / 2 - d by linarith) (show 0 < 1 / 2 + d by linarith)]
  have h := mul_le_mul_of_nonneg_left (entropy_gap_upper (show 0 ≤ 4 * d ^ 2 by positivity) ha) hk
  have hp : 0 < 1 + 2 * d := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have ht : (1 + 2 * d)⁻¹ - 1 = -(2 / (1 + 2 * d) * d) := by field_simp; ring
  rw [ht] at hl
  have hc := mul_le_mul_of_nonneg_right hm hd.le
  rw [show k * ((4 * d ^ 2) ^ 2 / (2 * (1 - 4 * d ^ 2) ^ 2)) =
    8 * k * d ^ 3 / (1 - 4 * d ^ 2) ^ 2 * d by field_simp [ne_of_gt (sub_pos.mpr ha)]; ring] at h
  linarith

#print axioms Arxiv.«0911.2077».UpperHalf.entropy_gap_upper
#print axioms Arxiv.«0911.2077».UpperHalf.slope_log_margin

end Arxiv.«0911.2077».UpperHalf
