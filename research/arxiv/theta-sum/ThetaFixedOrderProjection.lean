import ThetaFixedOrderFourierLoss

/-! The visible primitive Fourier projection is represented by real tables of fixed interaction order on bounded residues. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaFixedOrderProjection
open ThetaFixedOrderResidueTables (periods level periodic mem_periods)
open ThetaFixedOrderConductorPacking (fits)
open ThetaPairwiseFourierLoss (Character)
open ThetaFixedOrderFourierLoss (coeff floorRisk)
open ThetaLevelCoefficients (centered value)
open ThetaDirichletRows (symbol)
open ThetaPeriodMeans (OnMod)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def component (h d p : ℕ) : ℝ := ∑ χ : Character h,
  if χ.conductor=d then (value χ*conj (symbol χ.primitiveCharacter p)).re else 0

theorem component_period (r h : ℕ) : periodic r h (component h) := by
  intro d _ p
  apply sum_congr rfl
  intro χ _
  by_cases e : χ.conductor=d
  · subst d
    simp only [symbol,ZMod.natCast_mod]
  · simp only [if_neg e]

theorem real_model (r : ℕ) {h p : ℕ} (cop : p.Coprime (level h)) :
    ThetaFixedOrderResidueTables.model r h (component h) p=(ThetaFiniteProjection.model (coeff r h) p).re := by
  classical
  unfold ThetaFixedOrderResidueTables.model component ThetaFiniteProjection.model
  rw [sum_comm,re_sum]
  apply sum_congr rfl
  intro χ _
  have same : symbol χ.primitiveCharacter p=symbol χ p := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a:=(p:ℤ)) (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr cop)
    simpa only [symbol,Int.cast_natCast] using e
  by_cases b : fits r h χ.conductor
  · have mem := mem_periods.mpr b
    simp [coeff,b,mem,same]
  · have ne : χ.conductor∉periods r h := fun m => b (mem_periods.mp m)
    simp [coeff,b,ne]

theorem attained (r h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => (centered p-ThetaFixedOrderResidueTables.model r h (component h) p)^2)) atTop
      (𝓝 (floorRisk r h)) := by
  obtain ⟨L,lo,lim⟩ := ThetaFixedOrderFourierLoss.table_risk (component_period r h) hAP
  have alt : Tendsto (primeMean (fun p => (centered p-(ThetaFiniteProjection.model (coeff r h) p).re)^2)) atTop (𝓝 L) := by
    refine ThetaHardyAdditivePeriods.replace ?_ lim
    filter_upwards [eventually_gt_atTop (level h)] with p big pr
    rw [real_model r (pr.coprime_iff_not_dvd.mpr (fun dv => big.not_ge (Nat.le_of_dvd (Nat.lcmUpto_pos h) dv)))]
  have le := le_of_tendsto_of_tendsto' alt (ThetaFixedOrderFourierLoss.optimal_coeff r h hAP) (fun X => by
    unfold primeMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro p _
    have re := abs_re_le_norm ((centered p:ℂ)-ThetaFiniteProjection.model (coeff r h) p)
    simp only [sub_re,ofReal_re] at re
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) re 2)
  rwa [le_antisymm le lo] at lim

end Arxiv.«2501.03234».ThetaFixedOrderProjection
#print axioms Arxiv.«2501.03234».ThetaFixedOrderProjection.real_model
#print axioms Arxiv.«2501.03234».ThetaFixedOrderProjection.attained
