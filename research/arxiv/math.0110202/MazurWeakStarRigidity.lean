import MazurInvariantDualLaws
import Mathlib.Analysis.Normed.Module.WeakDual

/-! The weak-star Borel formulation and the exact Hilbert-space conclusion. -/

open MeasureTheory Metric MulAction TopologicalSpace

namespace Arxiv.«math.0110202».DualMoments

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def weakPull (T : E ≃ₗᵢ[ℝ] E) (L : WeakDual ℝ E) : WeakDual ℝ E :=
  StrongDual.toWeakDual (pull T L.toStrongDual)

theorem continuous_weakPull (T : E ≃ₗᵢ[ℝ] E) : Continuous (weakPull T) :=
  WeakDual.continuous_of_continuous_eval fun x => WeakDual.eval_continuous (T x)

set_option backward.isDefEq.respectTransparency false in
theorem weak_star_probability [SeparableSpace E]
    [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]
    [MeasurableSpace (WeakDual ℝ E)] [BorelSpace (WeakDual ℝ E)]
    (μ : Measure (WeakDual ℝ E)) [IsProbabilityMeasure μ]
    (invariant : ∀ T : E ≃ₗᵢ[ℝ] E, Measure.map (weakPull T) μ = μ)
    (inf : ¬ FiniteDimensional ℝ E) : μ = Measure.dirac 0 := by
  let _ : MeasurableSpace (Dual E) := ‹MeasurableSpace (WeakDual ℝ E)›
  let : IsProbabilityMeasure (μ : Measure (Dual E)) := ‹IsProbabilityMeasure μ›
  exact invariant_probability (E := E) μ (fun x => (WeakDual.eval_continuous x).measurable)
    (fun T => ⟨(continuous_weakPull T).measurable,invariant T⟩) inf

theorem original_of_detecting_moment {Ω : Type*} [MeasurableSpace Ω]
    [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]
    (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ)
    {u : E} (hu : ‖u‖=1) (detect : 0 < moment μ Y u) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      Nonempty (E ≃ₗᵢ[ℝ] H) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ
    (hilbert_of_second_moment μ Y inv fi hu detect).parallelogram_identity
  exact ⟨E,inferInstance,inferInstance,⟨LinearIsometryEquiv.refl ℝ E⟩⟩

theorem source_type : (type_of% @Arxiv.«math.0110202».banach_mazur_rotation_problem.{u,v}) =
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
      [IsPretransitive (X ≃ₗᵢ[ℝ] X) (sphere (0:X) 1)], ∃ (H : Type v) (_ : NormedAddCommGroup H)
        (_ : InnerProductSpace ℝ H), Nonempty (X ≃ₗᵢ[ℝ] H)) := rfl

#print axioms Arxiv.«math.0110202».DualMoments.weak_star_probability
#print axioms Arxiv.«math.0110202».DualMoments.original_of_detecting_moment
#print axioms Arxiv.«math.0110202».DualMoments.source_type

end Arxiv.«math.0110202».DualMoments
