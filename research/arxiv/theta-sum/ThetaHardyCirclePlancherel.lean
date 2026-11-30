import ThetaHardyCircleDensity
import ThetaHardyDensityFromTests

/-! The square-summable Fourier coefficient criterion yields a square-integrable circle density. -/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ComplexConjugate InnerProductSpace BoundedContinuousFunction
namespace Arxiv.«2501.03234».ThetaHardyCirclePlancherel
open ThetaHardyCircleDensity ThetaHardyDensityFromTests
variable {T : ℝ} [Fact (0<T)]

theorem density (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    (hs : Summable (fun i : ℤ => ‖coefficients μ i‖^2)) :
    ∃ g : AddCircle T → ℝ, Measurable g ∧ MemLp g 2 AddCircle.haarAddCircle ∧
      μ=AddCircle.haarAddCircle.withDensity (fun x => ENNReal.ofReal (g x)) := by
  let ν := @AddCircle.haarAddCircle T _
  obtain ⟨h,H⟩ := represent μ hs
  let g (x : AddCircle T) := (h x).re
  have gmeas : Measurable g := Complex.measurable_re.comp (Lp.stronglyMeasurable h).measurable
  have gm : MemLp g 2 ν := (Lp.memLp h).mono gmeas.aestronglyMeasurable (Eventually.of_forall (fun x =>
    show ‖(h x).re‖≤‖h x‖ from Complex.abs_re_le_norm _))
  have hi : Integrable (fun x => h x) ν := (Lp.memLp h).integrable (by norm_num)
  refine ⟨g,gmeas,gm,recover μ ν gmeas (gm.integrable (by norm_num)) ?_⟩
  intro f
  let F : C(AddCircle T,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have eq := H F
  rw [MeasureTheory.L2.inner_def] at eq
  have hv := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ν F
  have right : (∫ x, ⟪h x,(ContinuousMap.toLp 2 ν ℂ F) x⟫_ℂ ∂ν) =
      ∫ x, conj (h x)*(f x:ℂ) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx,RCLike.inner_apply']
    rfl
  change (∫ x,(f x:ℂ) ∂μ)=_ at eq
  rw [right,integral_complex_ofReal] at eq
  have i : Integrable (fun x => conj (h x)*(f x:ℂ)) ν := by
    have cj : Integrable (fun x => conj (h x)) ν := Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
    apply cj.mul_bdd F.continuous.aestronglyMeasurable (c:=‖f‖)
    exact Eventually.of_forall (fun x => by simpa [F] using f.norm_coe_le_norm x)
  have e := congrArg Complex.re eq
  change (∫ x,f x ∂μ)=RCLike.re (∫ x,conj (h x)*(f x:ℂ) ∂ν) at e
  rw [←integral_re i] at e
  simpa [g,Complex.mul_re] using e

#print axioms density
end Arxiv.«2501.03234».ThetaHardyCirclePlancherel
