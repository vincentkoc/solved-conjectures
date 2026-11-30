import ThetaPairwiseFourierLoss

/-! The visible primitive Fourier projection is represented by real tables on pairs of bounded residues. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaPairwiseProjection
open ThetaPairwiseResidueTables (pairs joint covers level periodic)
open ThetaPairwiseFourierLoss (Character coeff floorRisk)
open ThetaLevelCoefficients (centered value)
open ThetaDirichletRows (symbol)
open ThetaPeriodMeans (OnMod)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def component (h : ℕ) (z : ℕ × ℕ) (p : ℕ) : ℝ := by
  classical exact ∑ χ : Character h,if hc : covers h χ.conductor then
    (if hc.choose=z then (value χ*conj (symbol χ.primitiveCharacter p)).re else 0) else 0

theorem periods (h : ℕ) : periodic h (component h) := by
  classical
  intro z _ p
  apply sum_congr rfl
  intro χ _
  by_cases c : covers h χ.conductor
  · simp only [dif_pos c]
    by_cases e : c.choose=z
    · simp only [if_pos e]
      have dvd : χ.conductor∣joint z := e ▸ c.choose_spec.2
      have per : OnMod χ.conductor (fun n => (value χ*conj (symbol χ.primitiveCharacter n)).re) :=
        fun n => by simp only [symbol,ZMod.natCast_mod]
      exact ThetaPeriodMeans.onMod_lift dvd per p
    · simp only [if_neg e]
  · simp only [dif_neg c]

theorem real_model {h p : ℕ} (cop : p.Coprime (level h)) :
    ThetaPairwiseResidueTables.model h (component h) p=(ThetaFiniteProjection.model (coeff h) p).re := by
  classical
  unfold ThetaPairwiseResidueTables.model component ThetaFiniteProjection.model
  rw [sum_comm,re_sum]
  apply sum_congr rfl
  intro χ _
  have same : symbol χ.primitiveCharacter p=symbol χ p := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a:=(p:ℤ)) (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr cop)
    simpa only [symbol,Int.cast_natCast] using e
  by_cases c : covers h χ.conductor
  · simp [coeff,c,c.choose_spec.1,same]
  · simp [coeff,c]

theorem attained (h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => (centered p-ThetaPairwiseResidueTables.model h (component h) p)^2)) atTop
      (𝓝 (floorRisk h)) := by
  obtain ⟨L,lo,lim⟩ := ThetaPairwiseFourierLoss.table_risk (periods h) hAP
  have alt : Tendsto (primeMean (fun p => (centered p-(ThetaFiniteProjection.model (coeff h) p).re)^2)) atTop (𝓝 L) := by
    refine ThetaHardyAdditivePeriods.replace ?_ lim
    filter_upwards [eventually_gt_atTop (level h)] with p big pr
    rw [real_model (pr.coprime_iff_not_dvd.mpr (fun dv => big.not_ge (Nat.le_of_dvd (Nat.lcmUpto_pos h) dv)))]
  have le := le_of_tendsto_of_tendsto' alt (ThetaPairwiseFourierLoss.optimal_coeff h hAP) (fun X => by
    unfold primeMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro p _
    have re := abs_re_le_norm ((centered p:ℂ)-ThetaFiniteProjection.model (coeff h) p)
    simp only [sub_re,ofReal_re] at re
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) re 2)
  rwa [le_antisymm le lo] at lim

end Arxiv.«2501.03234».ThetaPairwiseProjection
#print axioms Arxiv.«2501.03234».ThetaPairwiseProjection.real_model
#print axioms Arxiv.«2501.03234».ThetaPairwiseProjection.attained
