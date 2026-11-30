import MazurRotationMoments
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A trace bound on every finite-dimensional subspace. -/

open MeasureTheory Metric MulAction Finset

namespace Arxiv.«math.0110202».DualMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]

theorem slice_bound (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ) (bound : Integrable (fun w => ‖Y w‖^2) μ)
    {u : E} (hu : ‖u‖=1) (detect : 0 < moment μ Y u)
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] :
    (Module.finrank ℝ W:ℝ)*moment μ Y u ≤ ∫ w, ‖Y w‖^2 ∂μ := by
  classical
  let _ : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ
    (hilbert_of_second_moment μ Y inv fi hu detect).parallelogram_identity
  let b := stdOrthonormalBasis ℝ W
  have unit (i : Fin (Module.finrank ℝ W)) : ‖((b i:W):E)‖=1 := b.orthonormal.norm_eq_one i
  have eq (i : Fin (Module.finrank ℝ W)) : moment μ Y ((b i:W):E) = moment μ Y u := by
    rw [radial μ Y inv hu ((b i:W):E), unit]; ring
  have pt (w : Ω) : ∑ i, (Y w ((b i:W):E))^2 ≤ ‖Y w‖^2 := by
    let A := (Y w).comp W.subtypeL
    have tt := b.norm_dual A
    change ‖A‖^2 = ∑ i, (Y w ((b i:W):E))^2 at tt
    rw [← tt]
    have small : ‖A‖ ≤ ‖Y w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (Y w).le_opNorm x
    exact pow_le_pow_left₀ (norm_nonneg A) small 2
  calc
    _ = ∑ i, moment μ Y ((b i:W):E) := by simp [eq]
    _ = ∫ w, ∑ i, (Y w ((b i:W):E))^2 ∂μ := by
      rw [integral_finsetSum _ (fun i _ => fi ((b i:W):E))]; rfl
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun i _ => fi _) bound pt

theorem finite_of_second_moment (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ) (bound : Integrable (fun w => ‖Y w‖^2) μ)
    {u : E} (hu : ‖u‖=1) (detect : 0 < moment μ Y u) :
    FiniteDimensional ℝ E := by
  classical
  by_contra h
  have inf : Cardinal.aleph0 ≤ Module.rank ℝ E := by
    rwa [← not_lt, Module.rank_lt_aleph0_iff]
  obtain ⟨n,hn⟩ := exists_nat_gt ((∫ w, ‖Y w‖^2 ∂μ)/moment μ Y u)
  obtain ⟨v,iv⟩ := exists_linearIndependent_of_le_rank (R := ℝ) (M := E)
    ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans inf)
  let W := Submodule.span ℝ (Set.range v)
  let _ : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have sw := slice_bound μ Y inv fi bound hu detect W
  have dim : Module.finrank ℝ W=n := by
    simpa [W] using finrank_span_eq_card iv
  rw [dim] at sw
  exact (not_lt_of_ge sw) ((div_lt_iff₀ detect).mp hn)

#print axioms Arxiv.«math.0110202».DualMoments.slice_bound
#print axioms Arxiv.«math.0110202».DualMoments.finite_of_second_moment

end Arxiv.«math.0110202».DualMoments
