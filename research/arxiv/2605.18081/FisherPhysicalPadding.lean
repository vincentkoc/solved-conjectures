import FisherHeatRegularity
import FisherGaussianJensenGap

/-! Gaussian padding on the original weakly admissible densities. -/

open MeasureTheory Real
open scoped ContDiff

namespace Arxiv.«2605.18081».GaussianPadding

noncomputable def pad {d : ℕ} (f : E d → ℝ) (v : ℝ) : (k : ℕ) → E (d+k) → ℝ
  | 0 => f
  | k+1 => tensor (d := d+k) (k := 1) (pad f v k) (gauss v)

noncomputable def score {d : ℕ} (f : E d → ℝ) (t : ℝ) := fisherInformation (heatFlow f t)

theorem weak_tensor {d k : ℕ} {f : E d → ℝ} {g : E k → ℝ}
    (wf : IsWeaklyAdmissible f) (wg : IsWeaklyAdmissible g) :
    IsWeaklyAdmissible (tensor f g) := by
  obtain ⟨cf,pf,mf,ef⟩ := wf
  obtain ⟨cg,pg,mg,eg⟩ := wg
  have df := cf.differentiable (by simp)
  have dg := cg.differentiable (by simp)
  refine ⟨?_, fun x => mul_pos (pf _) (pg _), by rw [integral_tensor,mf,mg,mul_one], ?_⟩
  · let L := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := k))
    change ContDiff ℝ ∞ (fun x => f (L x).1 * g (L x).2)
    exact (cf.comp (contDiff_fst.comp L.contDiff)).mul (cg.comp (contDiff_snd.comp L.contDiff))
  · change Integrable (energy (tensor f g))
    rw [show energy (tensor f g) = (fun x => tensor (energy f) g x + tensor f (energy g) x) from funext (energy_tensor pf pg df dg)]
    exact (integrable_tensor ef (integrable_of_integral_eq_one mg)).add
      (integrable_tensor (integrable_of_integral_eq_one mf) eg)

theorem weak_pad {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f) {v : ℝ} (hv : 0 < v)
    (k : ℕ) : IsWeaklyAdmissible (pad f v k) := by
  induction k with
  | zero => exact wf
  | succ k ih => exact weak_tensor ih (weak_gauss hv)

theorem score_nonneg {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f) {t : ℝ} (ht : 0 < t) :
    0 ≤ score f t := by
  have hp := positive_heat wf.1.continuous wf.2.1 (integrable_of_integral_eq_one wf.2.2.1) ht
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hp x).le

private theorem one_step {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f) {v t : ℝ}
    (hv : 0 < v) (ht : 0 < t) :
    score (tensor f (gauss v)) t ≤ score f t+1/(v+t) ∧
    (0 < score f t → score (tensor f (gauss v)) t = score f t+1/(v+t)) := by
  let F := heatFlow f t
  let G := gauss (v+t)
  have cf := wf.1.continuous
  have pf := wf.2.1
  have fi := integrable_of_integral_eq_one wf.2.2.1
  have hF : ∀ x, 0 < F x := positive_heat cf pf fi ht
  have mF : ∫ x, F x = 1 := heat_mass cf pf wf.2.2.1 ht
  have dF : Differentiable ℝ F := differentiable_heat cf pf fi ht
  have vpos := add_pos hv ht
  have wG : IsWeaklyAdmissible G := weak_gauss vpos
  have iF := integrable_of_integral_eq_one mF
  have iG := integrable_of_integral_eq_one wG.2.2.1
  have dG := wG.1.differentiable (by simp)
  have eq : heatFlow (tensor f (gauss v)) t = tensor F G := by
    funext x; rw [original_heat_tensor f (gauss v) ht, heat_gauss hv ht]
  have eG : fisherInformation G = 1/(v+t) := fisher_gauss vpos
  have E : Integrable (energy F) → fisherInformation (tensor F G) = fisherInformation F + 1/(v+t) :=
    fun hf => (original_fisher_tensor hF wG.2.1 dF dG iF iG hf wG.2.2.2 mF wG.2.2.1).trans
      (by rw [eG])
  have eGi : Integrable (energy G) := wG.2.2.2
  have tee : energy (tensor F G) = fun x => tensor (energy F) G x + tensor F (energy G) x :=
    funext (energy_tensor hF wG.2.1 dF dG)
  unfold score
  rw [eq]
  refine ⟨?_, fun h => E (by by_contra hbad; exact h.ne' (integral_undef hbad))⟩
  by_cases h : Integrable (tensor (energy F) G)
  · change (∫ x, energy (tensor F G) x) ≤ _
    rw [tee]
    rw [integral_add h (integrable_tensor iF eGi), integral_tensor, integral_tensor,
      mF,wG.2.2.1,mul_one,one_mul]
    exact le_of_eq (by change fisherInformation F + fisherInformation G = _; rw [eG])
  · have bad : ¬ Integrable (energy (tensor F G)) := by
      rw [tee]
      exact fun hi => h ((integrable_add_iff_integrable_left (integrable_tensor iF eGi)).mp hi)
    change (∫ x, energy (tensor F G) x) ≤ _
    rw [integral_undef bad]
    exact add_nonneg (score_nonneg wf ht) (by positivity)

theorem score_pad {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f) {v t : ℝ}
    (hv : 0 < v) (ht : 0 < t) (k : ℕ) :
    score (pad f v k) t ≤ score f t+(k:ℝ)/(v+t) ∧
    (0 < score f t → score (pad f v k) t = score f t+(k:ℝ)/(v+t)) := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    have H := one_step (weak_pad wf hv k) hv ht
    change score (tensor (pad f v k) (gauss v)) t ≤ _ ∧ _
    push_cast
    constructor
    · linarith only [H.1,ih.1,add_div (k:ℝ) 1 (v+t)]
    · intro positive
      have P : 0 < score (pad f v k) t := by rw [ih.2 positive]; positivity
      change score (tensor (pad f v k) (gauss v)) t = _
      rw [H.2 P, ih.2 positive, add_div]; ring

#print axioms Arxiv.«2605.18081».GaussianPadding.weak_pad
#print axioms Arxiv.«2605.18081».GaussianPadding.score_pad

end Arxiv.«2605.18081».GaussianPadding
