import MazurWeakStarRigidity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ConditionalProbability

/-! An invariant dual probability in finite dimension, and the resulting dichotomy. -/

open MeasureTheory Metric MulAction TopologicalSpace ProbabilityTheory

namespace Arxiv.«math.0110202».DualMoments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def pullEquiv (T : E ≃ₗᵢ[ℝ] E) : Dual E ≃ᵢ Dual E where
  toFun := pull T
  invFun := pull T.symm
  left_inv L := by ext x; change L (T (T.symm x)) = L x; rw [T.apply_symm_apply]
  right_inv L := by ext x; change L (T.symm (T x)) = L x; rw [T.symm_apply_apply]
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro L M
    rw [dist_eq_norm, dist_eq_norm]
    have sub : pull T L - pull T M = pull T (L - M) := by ext x; rfl
    rw [sub, norm_pull]

private theorem strong_law [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace (Dual E)] [BorelSpace (Dual E)] :
    ∃ ν : Measure (Dual E), IsProbabilityMeasure ν ∧ ν {0} = 0 ∧
      ∀ T : E ≃ₗᵢ[ℝ] E, Measure.map (pull T) ν = ν := by
  let d := Module.finrank ℝ (Dual E)
  let h : Measure (Dual E) := μH[d]
  let S : Set (Dual E) := (fun L => ‖L‖) ⁻¹' Set.Ioo 0 2
  have hS : IsOpen S := isOpen_Ioo.preimage continuous_norm
  obtain ⟨L,hL,-⟩ := exists_dual_vector' ℝ (0:E)
  have hm : h S ≠ 0 := by
    apply (hS.measure_pos h ?_).ne'
    exact ⟨L, by change ‖L‖ ∈ Set.Ioo 0 2; rw [hL]; constructor <;> norm_num⟩
  have hfin : h S ≠ ⊤ := by
    have bound : h (closedBall (0 : Dual E) 2) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    apply ne_top_of_le_ne_top bound.ne
    apply measure_mono
    intro f hf
    exact mem_closedBall_zero_iff.mpr (le_of_lt hf.2)
  refine ⟨cond h S, cond_isProbabilityMeasure_of_finite hm hfin, ?_, ?_⟩
  · rw [cond_apply hS.measurableSet]
    have hi : S ∩ {0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro f ⟨hf,rfl⟩
      exact (lt_irrefl 0) (by simpa using hf.1)
    simp [hi]
  · intro T
    let e := pullEquiv T
    have pre : e ⁻¹' S = S := by
      ext f
      change (‖pull T f‖ ∈ Set.Ioo 0 2) ↔ (‖f‖ ∈ Set.Ioo 0 2)
      rw [norm_pull]
    change Measure.map e _ = _
    ext B hB
    rw [Measure.map_apply e.continuous.measurable hB, cond_apply hS.measurableSet,
      cond_apply hS.measurableSet]
    congr 1
    calc
      h (S ∩ (e ⁻¹' B)) = h (e ⁻¹' (S ∩ B)) := by rw [Set.preimage_inter, pre]
      _ = h (S ∩ B) := e.hausdorffMeasure_preimage _ _

theorem exists_invariant_weak_probability [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace (WeakDual ℝ E)] [BorelSpace (WeakDual ℝ E)] :
    ∃ μ : Measure (WeakDual ℝ E), IsProbabilityMeasure μ ∧ μ {0} = 0 ∧
      ∀ T : E ≃ₗᵢ[ℝ] E, Measure.map (weakPull T) μ = μ := by
  let _ : MeasurableSpace (Dual E) := borel (Dual E)
  let _ : BorelSpace (Dual E) := ⟨rfl⟩
  obtain ⟨ν,hν,hzero,hinv⟩ := strong_law (E := E)
  let i : Dual E → WeakDual ℝ E := StrongDual.toWeakDual
  have hi : Measurable i := NormedSpace.Dual.toWeakDual_continuous.measurable
  let := hν
  refine ⟨Measure.map i ν, Measure.isProbabilityMeasure_map hi.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply hi (measurableSet_singleton _)]
    exact hzero
  · intro T
    have hp : Measurable (pull T) := (pullEquiv T).continuous.measurable
    rw [Measure.map_map (continuous_weakPull T).measurable hi]
    change Measure.map (i ∘ pull T) ν = Measure.map i ν
    rw [← Measure.map_map hi hp, hinv]

theorem finite_iff_invariant_law [Nontrivial E] [SeparableSpace E]
    [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]
    [MeasurableSpace (WeakDual ℝ E)] [BorelSpace (WeakDual ℝ E)] :
    FiniteDimensional ℝ E ↔ ∃ μ : Measure (WeakDual ℝ E), IsProbabilityMeasure μ ∧
      μ ≠ Measure.dirac 0 ∧ ∀ T : E ≃ₗᵢ[ℝ] E, Measure.map (weakPull T) μ = μ := by
  constructor
  · intro h
    obtain ⟨μ,pm,hz,inv⟩ := exists_invariant_weak_probability (E := E)
    refine ⟨μ,pm,?_,inv⟩
    rintro rfl
    simp at hz
  · rintro ⟨μ,pm,ne,inv⟩
    by_contra inf
    exact ne (weak_star_probability μ inv inf)

#print axioms Arxiv.«math.0110202».DualMoments.exists_invariant_weak_probability
#print axioms Arxiv.«math.0110202».DualMoments.finite_iff_invariant_law

end Arxiv.«math.0110202».DualMoments
