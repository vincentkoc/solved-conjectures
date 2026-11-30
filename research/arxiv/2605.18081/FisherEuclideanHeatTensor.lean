import FormalConjectures.Arxiv.«2605.18081».FisherInformationConvexity

/-! Product densities under the original Euclidean heat kernel. -/

open MeasureTheory Real

namespace Arxiv.«2605.18081».GaussianPadding

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def splitIso (d k : ℕ) : E (d+k) ≃ₗᵢ[ℝ] WithLp 2 (E d × E k) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

noncomputable def split (d k : ℕ) : E (d+k) ≃ᵐ E d × E k :=
  (splitIso d k).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

theorem split_volume (d k : ℕ) : MeasurePreserving (split d k) volume volume :=
  (splitIso d k).measurePreserving.trans (WithLp.volume_preserving_ofLp ..)

noncomputable def tensor {d k : ℕ} (f : E d → ℝ) (g : E k → ℝ) (x : E (d+k)) : ℝ :=
  f ((split d k x).1)*g ((split d k x).2)

theorem integral_tensor {d k : ℕ} (f : E d → ℝ) (g : E k → ℝ) :
    (∫ x, tensor f g x) = (∫ y, f y)*(∫ z, g z) := by
  rw [← integral_prod_mul]
  exact (split_volume d k).integral_comp' (fun p => f p.1*g p.2)

noncomputable def kernel (d : ℕ) (t : ℝ) (x y : E d) :=
  (2*π*t)^(-(d:ℝ)/2)*exp (-‖x-y‖^2/(2*t))

private theorem split_dist (d k : ℕ) (x y : E (d+k)) :
    ‖x-y‖^2 = ‖(split d k x).1-(split d k y).1‖^2 +
      ‖(split d k x).2-(split d k y).2‖^2 := by
  rw [← (splitIso d k).norm_map (x-y), WithLp.prod_norm_sq_eq_of_L2, map_sub]
  rfl

theorem kernel_tensor {d k : ℕ} (t : ℝ) (ht : 0<t) (x y : E (d+k)) :
    kernel (d+k) t x y = kernel d t (split d k x).1 (split d k y).1 *
      kernel k t (split d k x).2 (split d k y).2 := by
  unfold kernel
  rw [split_dist d k x y]
  push_cast
  rw [show -((d:ℝ)+(k:ℝ))/2 = -(d:ℝ)/2 + -(k:ℝ)/2 by ring,
      rpow_add (by positivity),
      show -(‖(split d k x).1-(split d k y).1‖^2+‖(split d k x).2-(split d k y).2‖^2)/(2*t)
        = -‖(split d k x).1-(split d k y).1‖^2/(2*t) +
          -‖(split d k x).2-(split d k y).2‖^2/(2*t) by ring, exp_add]
  ring

theorem original_heat_tensor {d k : ℕ} (f : E d → ℝ) (g : E k → ℝ) {t : ℝ} (ht : 0<t)
    (x : E (d+k)) : heatFlow (tensor f g) t x = tensor (heatFlow f t) (heatFlow g t) x := by
  let A (y : E d) := f y*kernel d t (split d k x).1 y
  let B (z : E k) := g z*kernel k t (split d k x).2 z
  change (∫ y, tensor f g y*kernel (d+k) t x y) = (∫ y, A y)*(∫ z, B z)
  rw [← integral_tensor]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernel_tensor t ht]
  unfold tensor A B
  ring

#print axioms Arxiv.«2605.18081».GaussianPadding.split_volume
#print axioms Arxiv.«2605.18081».GaussianPadding.integral_tensor
#print axioms Arxiv.«2605.18081».GaussianPadding.original_heat_tensor

end Arxiv.«2605.18081».GaussianPadding
