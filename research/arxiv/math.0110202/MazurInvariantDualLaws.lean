import MazurVanishingCovariance

/-! Finite invariant Borel measures on the dual, without any moment assumption. -/

open MeasureTheory Metric MulAction Filter TopologicalSpace

namespace Arxiv.«math.0110202».DualMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

noncomputable def pull (T : E ≃ₗᵢ[ℝ] E) (L : Dual E) : Dual E :=
  L.comp T.toContinuousLinearEquiv.toContinuousLinearMap

theorem norm_pull (T : E ≃ₗᵢ[ℝ] E) (L : Dual E) : ‖pull T L‖ = ‖L‖ :=
  L.opNorm_comp_linearIsometryEquiv T

private noncomputable def clip (n : ℕ) (L : Dual E) : Dual E :=
  if ‖L‖≤n then L else 0

private theorem clip_norm (n : ℕ) (L : Dual E) : ‖clip n L‖ ≤ n := by
  unfold clip; split <;> simp_all

private theorem clip_pull (n : ℕ) (T : E ≃ₗᵢ[ℝ] E) (L : Dual E) :
    clip n (pull T L) = pull T (clip n L) := by
  unfold clip
  rw [norm_pull]; split <;> rfl

variable [MeasurableSpace (Dual E)] [SeparableSpace E]

theorem measurable_dual_norm (coord : ∀ x : E, Measurable (fun L : Dual E => L x)) :
    Measurable (fun L : Dual E => ‖L‖) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · obtain ⟨s,ds⟩ := exists_dense_seq E
    have eq : (fun L : Dual E => ‖L‖) ⁻¹' Set.Iic r =
        ⋂ n : ℕ, {L : Dual E | ‖L (s n)‖ ≤ r*‖s n‖} := by
      ext L
      simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · exact fun h n => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      · intro h
        apply L.opNorm_le_bound hr
        intro x
        exact ds.induction_on x (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) h
    rw [eq]
    exact MeasurableSet.iInter fun n => measurableSet_le (coord (s n)).norm measurable_const
  · have empty : (fun L : Dual E => ‖L‖) ⁻¹' Set.Iic r = ∅ := by
      ext L; simp; exact lt_of_lt_of_le (lt_of_not_ge hr) (norm_nonneg _)
    rw [empty]; exact MeasurableSet.empty

private theorem meas_clip (coord : ∀ x : E, Measurable (fun L : Dual E => L x)) (n : ℕ) : Measurable (clip n : Dual E → Dual E) :=
  Measurable.ite (measurableSet_le (measurable_dual_norm coord) measurable_const)
    measurable_id measurable_const

private theorem clipped_eval (coord : ∀ x : E, Measurable (fun L : Dual E => L x)) (n : ℕ) (x : E) :
    Measurable (fun L : Dual E => (clip n L x)^2) :=
  ((coord x).comp (meas_clip coord n)).pow_const _

variable [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]

theorem invariant_dual_ae_zero (μ : Measure (Dual E)) [IsFiniteMeasure μ]
    (coord : ∀ x : E, Measurable (fun L : Dual E => L x))
    (invariant : ∀ T : E ≃ₗᵢ[ℝ] E, MeasurePreserving (pull T) μ μ)
    (inf : ¬ FiniteDimensional ℝ E) : ∀ᵐ L ∂μ, L = 0 := by
  have zero (n : ℕ) : ∀ᵐ L ∂μ, clip n L = 0 := by
    apply ae_zero_of_infinite μ (clip n) _ _ _ inf
    · intro T x
      have h := integral_map (μ := μ) (invariant T).measurable.aemeasurable
        (clipped_eval coord n x).aestronglyMeasurable
      rw [(invariant T).map_eq] at h
      change (∫ L, (clip n L x)^2 ∂μ) = ∫ L, (clip n (pull T L) x)^2 ∂μ at h
      simp_rw [clip_pull] at h
      exact h.symm
    · intro x
      apply Integrable.of_bound (clipped_eval coord n x).aestronglyMeasurable (((n:ℝ)*‖x‖)^2)
      filter_upwards with L
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact ((clip n L).le_opNorm x).trans (mul_le_mul_of_nonneg_right (clip_norm n L) (norm_nonneg _))
    · apply Integrable.of_bound (((measurable_dual_norm coord).comp (meas_clip coord n)).pow_const
          2).aestronglyMeasurable ((n:ℝ)^2)
      filter_upwards with L
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (clip_norm n L) _
  filter_upwards [ae_all_iff.mpr zero] with L h
  obtain ⟨n,hn⟩ := exists_nat_ge ‖L‖
  simpa [clip, hn] using h n

theorem invariant_probability (μ : Measure (Dual E)) [IsProbabilityMeasure μ]
    (coord : ∀ x : E, Measurable (fun L : Dual E => L x))
    (invariant : ∀ T : E ≃ₗᵢ[ℝ] E, MeasurePreserving (pull T) μ μ)
    (inf : ¬ FiniteDimensional ℝ E) : μ = Measure.dirac 0 := by
  let idD := (id : Dual E → Dual E)
  have h := invariant_dual_ae_zero μ coord invariant inf
  calc
    μ = Measure.map idD μ := Measure.map_id.symm
    _ = Measure.map (fun _ : Dual E => (0 : Dual E)) μ := Measure.map_congr h
    _ = _ := by simp

#print axioms Arxiv.«math.0110202».DualMoments.invariant_dual_ae_zero
#print axioms Arxiv.«math.0110202».DualMoments.invariant_probability

end Arxiv.«math.0110202».DualMoments
