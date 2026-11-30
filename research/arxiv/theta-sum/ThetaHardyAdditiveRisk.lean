import ThetaHardyConductorProjection
import ThetaHardyAdditivePeriods

/-! Exact error and optimal population prediction by sums of small-modulus periodic functions. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaHardyAdditiveRisk
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyConductorProjection (Character modes omitted)
open ThetaVarianceExhaustion (transform)
open ThetaLevelCoefficients (centered value)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaFiniteProjection (model)
open ThetaDirichletRows (symbol)
local instance (h : ℕ) : NeZero h.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def penalty (h : ℕ) (g : ℕ → ℕ → ℝ) := ∑ χ∈modes h,‖value χ-transform h.factorial (bank h g) χ‖^2

theorem exact_risk {h : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic h g) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => (centered p-bank h g p)^2)) atTop (𝓝 (omitted h+penalty h g)) := by
  let b := transform h.factorial (bank h g)
  apply ThetaHardyAdditivePeriods.replace (g:=fun p => ‖(centered p:ℂ)-model b p‖^2) _
    (ThetaHardyConductorProjection.pythagoras h b (ThetaHardyAdditivePeriods.support hg) hAP)
  filter_upwards [eventually_gt_atTop h.factorial] with p big pr
  have hc := pr.coprime_iff_not_dvd.mpr (fun dv => big.not_ge (Nat.le_of_dvd (Nat.factorial_pos h) dv))
  simp only [b,ThetaVarianceExhaustion.inversion (ThetaHardyAdditivePeriods.on_mod hg) hc,←ofReal_sub,norm_real,Real.norm_eq_abs,sq_abs]

def best (h : ℕ) (χ : Character h) := if χ.conductor≤h then value χ else 0

theorem best_risk (h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => ‖(centered p:ℂ)-model (best h) p‖^2)) atTop (𝓝 (omitted h)) := by
  have original := ThetaHardyConductorProjection.pythagoras h (best h) (fun χ hi => if_neg (not_le.mpr hi)) hAP
  have z : (∑ χ∈modes h,‖value χ-best h χ‖^2)=0 := sum_eq_zero (fun χ m => by
    have lo : χ.conductor≤h := (mem_filter.mp m).2
    simp [best,lo])
  rwa [z,add_zero] at original

def component (h d p : ℕ) : ℝ := ∑ χ : Character h,
  if χ.conductor=d then (value χ*conj (symbol χ.primitiveCharacter p)).re else 0

theorem component_period (h : ℕ) : periodic h (component h) := by
  intro d _ p
  apply sum_congr rfl
  intro χ _
  by_cases e : χ.conductor=d
  · subst d
    simp only [symbol,ZMod.natCast_mod]
  · simp only [if_neg e]

theorem real_model {h p : ℕ} (hc : p.Coprime h.factorial) : bank h (component h) p=(model (best h) p).re := by
  classical
  unfold bank component model
  rw [sum_comm,re_sum]
  apply sum_congr rfl
  intro χ _
  have same : symbol χ.primitiveCharacter p=symbol χ p := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a:=(p:ℤ)) (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc)
    simpa only [symbol,Int.cast_natCast] using e
  by_cases b : χ.conductor≤h
  · have mem : χ.conductor∈Icc 1 h := mem_Icc.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,b⟩
    simp [best,b,mem,same]
  · have ne : χ.conductor∉Icc 1 h := fun m => b (mem_Icc.mp m).2
    simp [best,b,ne]

end Arxiv.«2501.03234».ThetaHardyAdditiveRisk
#print axioms Arxiv.«2501.03234».ThetaHardyAdditiveRisk.exact_risk
#print axioms Arxiv.«2501.03234».ThetaHardyAdditiveRisk.best_risk
#print axioms Arxiv.«2501.03234».ThetaHardyAdditiveRisk.real_model
