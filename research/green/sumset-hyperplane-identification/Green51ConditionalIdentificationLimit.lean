import Green51HiddenCarrierExceptions
import Green51ObservableHyperplaneBudget

/-! # Conditional concentration of the unique-identification probability -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Filter Finset Real Green53BasisHoles Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Green51GrowingOmissionLaw Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51ConditionalPlaneRanks
open scoped Classical Pointwise Topology

noncomputable def mistakes (n c : ℕ) (p ε : ℝ) := prob p (univ : Finset (Cube (n+2)))
  (fun A => 0< contained 1 A ∧ ε≤|readout c A-rankLimit c|)

theorem finite_errors (c : ℕ) {ε : ℝ} (ep : 0<ε) : ∃ k : ℕ,∀ n (p : Set.Icc (0:ℝ) 1),
    mistakes n c p ε≤ prob (p:ℝ) (univ : Finset (Cube (n+2))) (fun A => A+A=univ)+
      prob (p:ℝ) (univ : Finset (Cube (n+2))) (fun A => 0< contained 1 A ∧ contained 1 A≤2^k) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ((product_limit c).eventually (Metric.ball_mem_nhds _ ep))
  refine ⟨j+1,fun n p => (prob_mono p.2.1 p.2.2 _ ?_).trans (prob_union p.2.1 p.2.2 _ _ _)⟩
  intro A _ h
  obtain ⟨pos,far⟩ := h
  by_cases full : A+A=univ
  · exact Or.inl full
  refine Or.inr ⟨pos,?_⟩
  obtain ⟨w,hw⟩ : ∃ w,w∉A+A := by
    by_contra! all
    exact full (Finset.eq_univ_of_forall all)
  by_contra! big
  have pop := normal_population A hw
  rw [←observable_dimension A hw] at pop
  have enough : j≤ bits A-1 := by
    by_contra! z
    have le : bits A≤ j+1 := by omega
    have pows := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have near := hj (bits A-1) enough
  rw [Real.dist_eq] at near
  rw [adaptive_score c A pos hw] at far
  exact (not_lt.mpr far) near

theorem conditional_mistakes (c : ℕ) {ε : ℝ} (ep : 0<ε) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x)) :
    Tendsto (fun n => mistakes n c (p n) ε/present n 1 (p n)) atTop (𝓝 0) := by
  have occ : Tendsto (fun n => present n 1 (p n)) atTop (𝓝 (normalCDF (-x))) := by
    exact (gaussian_readout (by decide : 0<1) p center).congr' (Eventually.of_forall fun n => (present_eq (by omega : 1< n+2) (p n)).symm)
  have first := (full_sumset_rare p center).div occ (Green51AffineCountConcentration.cdf_positive (-x)).ne'
  obtain ⟨k,hk⟩ := finite_errors c ep
  have total := first.add (bounded_family_rare k p center)
  simp only [zero_div,zero_add] at total
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds total
    (Eventually.of_forall fun n => div_nonneg (prob_unit (p n).2.1 (p n).2.2 _ _).1 (prob_unit (p n).2.1 (p n).2.2 _ _).1) ?_
  apply Eventually.of_forall
  intro n
  simp only [Pi.div_apply]
  rw [←add_div]
  exact div_le_div_of_nonneg_right (hk n (p n)) (prob_unit (p n).2.1 (p n).2.2 _ _).1

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.finite_errors
#print axioms Green51AdaptiveFlatIdentification.conditional_mistakes
