import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A finite measure with square-summable circle coefficients acts on continuous tests by an L² vector. -/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ComplexConjugate InnerProductSpace
namespace Arxiv.«2501.03234».ThetaHardyCircleDensity
variable {T : ℝ} [Fact (0<T)]

def functional (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] : C(AddCircle T,ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

lemma evaluation (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] (f : C(AddCircle T,ℂ)) :
    functional μ f=∫ x,f x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f)=_
  rw [←L1.integral_eq',L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜:=ℂ) μ f)

def coefficients (μ : Measure (AddCircle T)) (i : ℤ) :=
  conj (∫ x,fourier i x ∂μ)

theorem represent (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    (hs : Summable (fun i : ℤ => ‖coefficients μ i‖^2)) :
    ∃ h : Lp ℂ 2 (@AddCircle.haarAddCircle T _), ∀ f : C(AddCircle T,ℂ),
      (∫ x,f x ∂μ)=⟪h,ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f⟫_ℂ := by
  have mem : Memℓp (coefficients μ) 2 := memℓp_gen (by simpa using hs)
  let a : lp (fun _ : ℤ => ℂ) 2 := ⟨coefficients μ,mem⟩
  let h := (@fourierBasis T _).repr.symm a
  let J := (innerSL ℂ h).comp (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ)
  have dense : Dense (Submodule.span ℂ (Set.range (@fourier T)) : Set C(AddCircle T,ℂ)) := by
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  have eq : functional μ=J := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨i,rfl⟩
    rw [evaluation]
    change _=⟪h,fourierLp 2 i⟫_ℂ
    rw [←coe_fourierBasis,←inner_conj_symm,←HilbertBasis.repr_apply_apply]
    simp [h,a,coefficients]
  refine ⟨h,fun f => ?_⟩
  rw [←evaluation,eq]
  rfl

#print axioms represent
end Arxiv.«2501.03234».ThetaHardyCircleDensity
