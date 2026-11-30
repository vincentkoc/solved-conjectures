import ThetaHardySquareDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A finite measure dominated by a bounded multiple of an L² density has an L² density. -/
noncomputable section
open Filter MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyDominatedDensities

theorem dominated {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hc : 0≤C) (dom : μ≤ENNReal.ofReal C • ν) {g : ℝ → ℝ}
    (hg : MemLp g 2 volume) (eq : ν=volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∃ k : ℝ → ℝ, MemLp k 2 volume ∧ μ=volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
  let M := ENNReal.ofReal C • ν
  let : IsFiniteMeasure M := ⟨by simp only [M,Measure.smul_apply,smul_eq_mul];finiteness⟩
  let f (x : ℝ) := min (μ.rnDeriv M x) 1
  have fm : Measurable f := (μ.measurable_rnDeriv M).min measurable_const
  have bd (x : ℝ) : f x≤1 := min_le_right ..
  have ft (x : ℝ) : f x≠⊤ := ((bd x).trans_lt ENNReal.one_lt_top).ne
  have bound (x : ℝ) : (f x).toReal≤1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (bd x)
  have ac : μ≪M := fun s hs => le_zero_iff.mp ((dom s).trans_eq hs)
  have feq : f=ᵐ[M]μ.rnDeriv M := by
    filter_upwards [Measure.rnDeriv_le_one_of_le dom] with x hx
    exact min_eq_left hx
  have ident : μ=M.withDensity f := by
    rw [withDensity_congr_ae feq,Measure.withDensity_rnDeriv_eq _ _ ac]
  let k (x : ℝ) := (C*g x)*(f x).toReal
  have large : MemLp (fun x => C*g x) 2 volume := hg.const_mul C
  have small : MemLp k 2 volume := by
    apply large.mono ((large.aestronglyMeasurable).mul fm.ennreal_toReal.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖(C*g x)*(f x).toReal‖≤‖C*g x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (bound x)
  refine ⟨k,small,?_⟩
  have scale : M=volume.withDensity (fun x => ENNReal.ofReal (C*g x)) := by
    rw [show M=ENNReal.ofReal C • ν from rfl,eq,←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply congrArg volume.withDensity
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hc]
  rw [ident,scale,←withDensity_mul₀ large.aestronglyMeasurable.aemeasurable.ennreal_ofReal fm.aemeasurable]
  apply congrArg volume.withDensity
  funext x
  simp only [Pi.mul_apply,k,ENNReal.ofReal_mul' ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ft x)]

#print axioms dominated
end Arxiv.«2501.03234».ThetaHardyDominatedDensities
