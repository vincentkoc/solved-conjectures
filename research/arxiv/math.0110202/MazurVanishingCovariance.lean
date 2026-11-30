import MazurDualDimensionTrace

/-! Vanishing of every square-integrable invariant dual covariance in infinite dimension. -/

open MeasureTheory Metric MulAction Filter TopologicalSpace

namespace Arxiv.«math.0110202».DualMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]

theorem vanishing_of_infinite (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ) (bound : Integrable (fun w => ‖Y w‖^2) μ)
    (inf : ¬ FiniteDimensional ℝ E) (x : E) : moment μ Y x = 0 := by
  have pos : 0 ≤ moment μ Y x := integral_nonneg fun _ => sq_nonneg _
  by_contra ne
  have detect : 0 < moment μ Y x := lt_of_le_of_ne pos (Ne.symm ne)
  have xn : x≠0 := by rintro rfl; simp [moment] at ne
  let u := (‖x‖⁻¹ : ℝ) • x
  have hu : ‖u‖=1 := norm_smul_inv_norm xn
  have du : 0 < moment μ Y u := by
    dsimp [u]; rw [moment_smul]
    have nx := norm_pos_iff.mpr xn
    positivity
  exact inf (finite_of_second_moment μ Y inv fi bound hu du)

theorem ae_zero_of_infinite [SeparableSpace E] (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ) (bound : Integrable (fun w => ‖Y w‖^2) μ)
    (inf : ¬ FiniteDimensional ℝ E) : ∀ᵐ w ∂μ, Y w = 0 := by
  obtain ⟨s,ds⟩ := exists_dense_seq E
  have he (n : ℕ) : ∀ᵐ w ∂μ, Y w (s n) = 0 := by
    have zero := vanishing_of_infinite μ Y inv fi bound inf (s n)
    have ae := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (Y w (s n))) (fi _)).mp zero
    filter_upwards [ae] with w hw
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hw
  filter_upwards [ae_all_iff.mpr he] with w hw
  have same : (fun x => Y w x) = (fun _ : E => (0:ℝ)) :=
    ds.equalizer (Y w).continuous continuous_const (funext hw)
  ext x; exact congrFun same x

#print axioms Arxiv.«math.0110202».DualMoments.ae_zero_of_infinite

end Arxiv.«math.0110202».DualMoments
