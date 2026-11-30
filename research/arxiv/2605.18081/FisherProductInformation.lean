import FisherEuclideanHeatTensor

/-! Additivity of the pinned Fisher information for smooth positive product densities. -/

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace Arxiv.«2605.18081».GaussianPadding

noncomputable def energy {d : ℕ} (f : E d → ℝ) (x : E d) : ℝ :=
  ‖fderiv ℝ (fun y => log (f y)) x‖^2 * f x

theorem integrable_tensor {d k : ℕ} {f : E d → ℝ} {g : E k → ℝ}
    (hf : Integrable f) (hg : Integrable g) : Integrable (tensor f g) :=
  ((split_volume d k).integrable_comp_emb (split d k).measurableEmbedding).mpr
    (hf.mul_prod hg)

private noncomputable def leftMap (d k : ℕ) : E (d+k) →L[ℝ] E d :=
  (ContinuousLinearMap.fst ℝ _ _).comp EuclideanSpace.finAddEquivProd.toContinuousLinearMap

private noncomputable def rightMap (d k : ℕ) : E (d+k) →L[ℝ] E k :=
  (ContinuousLinearMap.snd ℝ _ _).comp EuclideanSpace.finAddEquivProd.toContinuousLinearMap

private theorem dual_sum_sq {d k : ℕ} (A : E d →L[ℝ] ℝ) (B : E k →L[ℝ] ℝ) :
    ‖A.comp (leftMap d k) + B.comp (rightMap d k)‖^2 = ‖A‖^2+‖B‖^2 := by
  let w := WithLp.toLp 2 ((toDual ℝ (E d)).symm A,(toDual ℝ (E k)).symm B)
  let v := (splitIso d k).symm w
  have eq : (toDual ℝ (E (d+k))) v = A.comp (leftMap d k)+B.comp (rightMap d k) := by
    ext y
    rw [toDual_apply_apply, ← (splitIso d k).inner_map_map]
    change ⟪splitIso d k ((splitIso d k).symm w),splitIso d k y⟫_ℝ = _
    rw [LinearIsometryEquiv.apply_symm_apply, WithLp.prod_inner_apply]
    change ⟪(toDual ℝ (E d)).symm A, leftMap d k y⟫_ℝ +
      ⟪(toDual ℝ (E k)).symm B, rightMap d k y⟫_ℝ = _
    simp
  rw [← eq, LinearIsometryEquiv.norm_map]
  change ‖(splitIso d k).symm w‖^2 = _
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(toDual ℝ (E d)).symm A‖^2 + ‖(toDual ℝ (E k)).symm B‖^2 = _
  simp

theorem energy_tensor {d k : ℕ} {f : E d → ℝ} {g : E k → ℝ}
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (df : Differentiable ℝ f)
    (dg : Differentiable ℝ g) (x : E (d+k)) :
    energy (tensor f g) x = tensor (energy f) g x + tensor f (energy g) x := by
  let l := leftMap d k
  let r := rightMap d k
  let F : E d → ℝ := fun y => log (f y)
  let G : E k → ℝ := fun y => log (g y)
  have hF : Differentiable ℝ F := df.log fun y => (pf y).ne'
  have hG : Differentiable ℝ G := dg.log fun y => (pg y).ne'
  have heq : (fun y => log (tensor f g y)) = fun y => F (l y)+G (r y) := by
    funext y
    exact Real.log_mul (pf _).ne' (pg _).ne'
  have D := ((hF (l x)).hasFDerivAt.comp x l.hasFDerivAt).add
    ((hG (r x)).hasFDerivAt.comp x r.hasFDerivAt)
  have hder : fderiv ℝ (fun y => log (tensor f g y)) x =
      (fderiv ℝ F (l x)).comp l + (fderiv ℝ G (r x)).comp r := by
    rw [heq]; exact D.fderiv
  unfold energy
  rw [hder, dual_sum_sq]
  change (‖fderiv ℝ F (l x)‖^2+‖fderiv ℝ G (r x)‖^2)*(f (l x)*g (r x)) =
    (‖fderiv ℝ F (l x)‖^2*f (l x))*g (r x)+f (l x)*(‖fderiv ℝ G (r x)‖^2*g (r x))
  ring

theorem original_fisher_tensor {d k : ℕ} {f : E d → ℝ} {g : E k → ℝ}
    (pf : ∀ x, 0 < f x) (pg : ∀ x, 0 < g x) (df : Differentiable ℝ f)
    (dg : Differentiable ℝ g) (if' : Integrable f) (ig : Integrable g)
    (ef : Integrable (energy f)) (eg : Integrable (energy g))
    (mf : ∫ x, f x = 1) (mg : ∫ x, g x = 1) :
    fisherInformation (tensor f g) = fisherInformation f + fisherInformation g := by
  change (∫ x, energy (tensor f g) x) = _
  simp_rw [energy_tensor pf pg df dg]
  rw [integral_add (integrable_tensor ef ig) (integrable_tensor if' eg),
    integral_tensor, integral_tensor, mf, mg, mul_one, one_mul]
  rfl

#print axioms Arxiv.«2605.18081».GaussianPadding.energy_tensor
#print axioms Arxiv.«2605.18081».GaussianPadding.original_fisher_tensor

end Arxiv.«2605.18081».GaussianPadding
