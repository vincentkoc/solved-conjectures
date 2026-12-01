import Green51CubicRectangularWindows

/-! # the two parity limits for literal cubic graph sumset covers -/

open scoped Pointwise

open Filter Module Green51FibreBalance Green51PowerOrbitOptima Green51EvenRelationCovers Green51ConditionalPlaneRanks
open scoped Topology Classical

namespace Green51CubicMatrixProfile

universe u

theorem critical_profile (d h : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (K : Type u) [Field K] [CharP K 2] [Algebra F K] [Fintype K],
      finrank F K=d+j → ∀ (z : Fin (d+j+(h+j)) → K) (e : ℕ),
      (∀ s : K,s≠0 ↔ s∈orbit K (2^(e+(d+j))-3)) →
      (Even (d+j) → |coverProbability z e-criticalMass d h| < ε) ∧
      (Odd (d+j) → |coverProbability z e-(if h < d then 0 else rankLimit (h-d))| < ε) := by
  have half : 0 < ε/2 := half_pos he
  have prod : Tendsto (fun j : ℕ => finiteProduct (h-d) (d+j)) atTop (𝓝 (rankLimit (h-d))) :=
    (product_limit (h-d)).comp (show Tendsto (fun j : ℕ => d+j) atTop atTop from
      (tendsto_add_atTop_nat d).congr (fun j => Nat.add_comm j d))
  have geo : Tendsto (fun j : ℕ => (1/2:ℝ)^(h+j)) atTop (𝓝 0) := by
    simpa only [pow_add,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).const_mul ((1/2:ℝ)^h)
  filter_upwards [eventually_ge_atTop 3,(field_decay d h).eventually (gt_mem_nhds half),
    (Metric.tendsto_nhds.mp (tends_mass d h)) (ε/2) half,
    (Metric.tendsto_nhds.mp prod) (ε/2) half,geo.eventually (gt_mem_nhds he)]
    with j large err mass rank negligible
  rw [Real.dist_eq] at mass rank
  intro K _ _ _ _ dim z e full
  obtain ⟨even,below,above⟩ := window_errors large dim z e full
  constructor
  · intro ev
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((even ev).trans_lt err) mass).trans_eq (add_halves ε))
  · intro odd
    split_ifs with lower
    · exact (below odd lower).trans_lt negligible
    · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((above odd (le_of_not_gt lower)).trans_lt err) rank).trans_eq (add_halves ε))

theorem physical_exponent_two (d h : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ (K : Type u) [Field K] [CharP K 2] [Algebra F K] [Fintype K],
      finrank F K=d+j → ∀ z : Fin (d+j+(h+j)) → K,
      (Even (d+j) → |coverProbability z 2-criticalMass d h| < ε) ∧
      (Odd (d+j) → |coverProbability z 2-(if h < d then 0 else rankLimit (h-d))| < ε) := by
  filter_upwards [critical_profile.{u} d h he] with j acc
  intro K _ _ _ _ dim z
  have card : Fintype.card K=2^(d+j) := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  exact acc K dim z 2 (Green51CriticalCubicParity.exponent_two_orbit card)

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.critical_profile
#print axioms Green51CubicMatrixProfile.physical_exponent_two
