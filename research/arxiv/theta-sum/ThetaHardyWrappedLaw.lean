import ThetaHardyLawFourierSamples
import ThetaHardyCircleDensity

/-! Fourier coefficients of the Hardy prime law wrapped onto any circle. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaHardyWrappedLaw
open ThetaHardyLawFourierSamples ThetaHardyCircleDensity
variable {T : ℝ} [Fact (0<T)]

def project (T : ℝ) (x : ℝ) : AddCircle T := x
def wrapped {d : ℝ} (hd : 0<d) (T : ℝ) := (law hd).map (project T)
instance {d : ℝ} (hd : 0<d) : IsProbabilityMeasure (law hd) := by
  unfold law
  infer_instance
instance {d : ℝ} (hd : 0<d) : IsProbabilityMeasure (wrapped hd T) :=
  Measure.isProbabilityMeasure_map (AddCircle.continuous_mk' T).measurable.aemeasurable

lemma coefficient {d : ℝ} (hd : 0<d) (n : ℤ) :
    coefficients (wrapped hd T) n=conj (charFun (law hd) (2*π/T*n)) := by
  unfold coefficients wrapped
  rw [integral_map (φ:=project T) (μ:=law hd) (AddCircle.continuous_mk' T).measurable.aemeasurable (fourier n).continuous.aestronglyMeasurable,
    charFun_apply_real]
  congr 1
  apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
  change fourier n (x:AddCircle T)=_
  rw [fourier_coe_apply]
  push_cast
  congr 1
  ring

theorem summable {d : ℝ} (hd : 0<d) :
    Summable (fun i : ℤ => ‖coefficients (wrapped hd T) i‖^2) := by
  have pos : 0<T := Fact.out
  simpa only [coefficient,Complex.norm_conj] using (samples hd (c:=2*π/T) (by positivity))

#print axioms coefficient
#print axioms summable
end Arxiv.«2501.03234».ThetaHardyWrappedLaw
