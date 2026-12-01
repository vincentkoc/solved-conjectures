import MoserWormCircleInball

/-! Absorb additive placement errors into a homothety of a convex cover. -/

set_option pp.fullNames true

open scoped Pointwise

namespace MoserWorm.FiniteTests

open Set Metric

def NearFits (δ : ℝ) (w X : Set Plane) : Prop :=
  ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), e.toLinearEquiv.det = 1 ∧
    ∀ z ∈ w, ∃ y ∈ X, dist z (e y + v) ≤ δ

private theorem shifted_mem {X : Set Plane} (hX : Convex ℝ X) {c u y : Plane}
    (hc : closedBall c radius ⊆ X) (hy : y ∈ X) {a : ℝ} (ha : 0 < a)
    (hd : dist u y ≤ a * radius) :
    u + a • c ∈ (1 + a) • X := by
  let b := c + a⁻¹ • (u-y)
  have hb : b ∈ X := by
    apply hc
    rw [mem_closedBall, dist_eq_norm]
    change ‖c + a⁻¹ • (u-y) - c‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
      ← dist_eq_norm, ← div_eq_inv_mul, div_le_iff₀ ha]
    linarith
  have hm : y + a • b ∈ (1+a) • X := by
    obtain ⟨z, hz, he⟩ := hX.exists_mem_add_smul_eq hy hb (zero_le_one : (0 : ℝ) ≤ 1) ha.le
    exact ⟨z, hz, by simpa using he⟩
  dsimp [b] at hm
  rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at hm
  convert hm using 1
  abel

theorem dilated_fit {w X : Set Plane} (hX : Convex ℝ X)
    {c : Plane} (hc : closedBall c radius ⊆ X) {a : ℝ} (ha : 0 < a)
    (hn : NearFits (a * radius) w X) : Fits w ((1+a) • X) := by
  obtain ⟨e, v, he, hn⟩ := hn
  refine ⟨e, v - e (a • c), he, ?_⟩
  intro z hz
  obtain ⟨y, hy, hd⟩ := hn z hz
  let u := e.symm (z-v)
  have d : dist u y ≤ a * radius := by
    rw [← e.dist_map u y]
    simpa [u, dist_eq_norm, sub_sub, add_comm] using hd
  refine ⟨u + a • c, shifted_mem hX hc hy ha d, ?_⟩
  change e (u + a • c) + (v - e (a • c)) = z
  rw [map_add]
  simp only [u, e.apply_symm_apply]
  abel

theorem thickened_fit {δ : ℝ} {w X : Set Plane} (hn : NearFits δ w X) :
    Fits w (Metric.cthickening δ X) := by
  obtain ⟨e, v, he, hn⟩ := hn
  refine ⟨e, v, he, ?_⟩
  intro z hz
  obtain ⟨y, hy, hd⟩ := hn z hz
  refine ⟨e.symm (z-v), mem_cthickening_of_dist_le _ y _ X hy ?_, by simp⟩
  rw [← e.dist_map (e.symm (z-v)) y]
  simpa [dist_eq_norm, sub_sub, add_comm] using hd

#print axioms dilated_fit
#print axioms thickened_fit

end MoserWorm.FiniteTests
