import ThetaHardyPowerCenter

/-! Separated support points of the signed power law at every fixed exponent. -/
noncomputable section
open Finset Real Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPowerIdentity
open ThetaPoweredHardyBias ThetaHardyPowerReflection ThetaHardyPowerFunction ThetaHardyPowerPeriods
open ThetaProfiniteUnits ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection ThetaSignedExtremeSpectrum
open ThetaExtremeHardyBias

lemma finite_anchor (d : ℝ) (H : ℕ) : ∑ z ∈ window H, aTerm d z = anchor H d := by
  unfold aTerm anchor
  simp_rw [ite_and]
  rw [← sum_filter,cut,sum_filter]

theorem anchor_limit {d : ℝ} (hd : 0<d) : Tendsto (fun H => anchor H d) atTop (𝓝 (center d)) := by
  have h := (summable_center hd).hasSum.comp window_limit
  simpa only [Function.comp_def,center,finite_anchor] using h

lemma first_local (d : ℝ) {H : ℕ} (hH : 2≤H) : cylinder H (periodic H d) 1=coefficient H d := by
  have hf : 1<H.factorial := lt_of_lt_of_le (by decide : 1<Nat.factorial 2) (Nat.factorial_le hH)
  unfold ThetaProfiniteUnits.cylinder periodic coefficient
  rw [map_one,Units.val_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hf]
  apply sum_congr rfl
  rintro ⟨u,b⟩ _
  simp [rowSign,ThetaCotangentTriangle.reciprocalSign,plus,parity,ZMod.val_natCast]

lemma anchor_pair {d : ℝ} (hd : 0<d) {H : ℕ} (hH : 1≤H) :
    2*anchor H d ≤ coefficient H d+1 := by
  let a (z : ℕ × ℕ) := if z.2=1 then weight z^(1+d) else 0
  have h₁ : (∑ z ∈ labels H,a z)=anchor H d := (sum_filter ..).symm
  have h₂ : (∑ z ∈ labels H,a z.swap)=anchor H d := by
    rw [← h₁]
    exact sum_nbij' Prod.swap Prod.swap (fun _ h => swap_mem h) (fun _ h => swap_mem h)
      (by simp) (by simp) (fun _ _ => rfl)
  have e (b : ℕ) (hb : 0<b) : plus (1,b)=1 := by
    by_cases h : b=1
    · simp [h,plus]
    · exact plus_small (by omega) rfl
  have hbound (z : ℕ × ℕ) (hz : z ∈ labels H) :
      a z+a z.swap ≤ paired z*weight z^d+(if z=(1,1) then 1 else 0) := by
    obtain ⟨u,b⟩ := z
    obtain ⟨hu,hb,_⟩ := spec.mp hz
    have hw : weight (b,u)=weight (u,b) := by simp [weight,mul_comm]
    have he : paired (u,b)*weight (u,b)^d =
        ((plus (u,b)+plus (b,u))/2)*weight (u,b)^(1+d) := by
      rw [add_comm 1 d,rpow_add_one' (weight_nonneg _) (by linarith : d+1≠0)]
      unfold paired
      dsimp only [Prod.swap_prod_mk]
      ring
    by_cases h : u=1 <;> by_cases h' : b=1
    · subst u;subst b;norm_num [a,weight,paired,plus]
    · rw [he];subst u
      simp only [a,Prod.swap_prod_mk,h',if_false,if_true,zero_add,hw,e b hb.1,
        show plus (b,1)=1 by simp [plus]]
      simp [h']
    · rw [he];subst b
      simp only [a,Prod.swap_prod_mk,h,if_false,if_true,add_zero,hw,e u hu.1,
        show plus (u,1)=1 by simp [plus]]
      simp [h]
    · simpa [a,h,h'] using mul_nonneg (nonneg hz) (rpow_nonneg (weight_nonneg (u,b)) d)
  have hs := sum_le_sum hbound
  simp only [sum_add_distrib,h₁,h₂,← paired_sum H hd.le] at hs
  have hz : (1,1) ∈ labels H := by apply spec.mpr;simp;exact hH
  simp [hz] at hs
  linarith only [hs]

theorem points {d : ℝ} (hd : 0<d) :
    2*center d-1 ≤ mark d 1 ∧ mark d opposite≤1 := by
  have hmark : Tendsto (fun H => coefficient H d) atTop (𝓝 (mark d 1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ThetaHardyPowerFunction.uniform hd hε,eventually_ge_atTop 2] with H hh hH
    simpa only [Real.dist_eq,← first_local d hH,abs_sub_comm] using hh 1
  have h := le_of_tendsto_of_tendsto ((anchor_limit hd).const_mul 2) (hmark.add_const 1)
    ((eventually_ge_atTop 1).mono (fun _ hH => anchor_pair hd hH))
  have hr := reflect hd (1:G)
  rw [mul_one] at hr
  constructor <;> linarith only [h,hr]

theorem separation {d : ℝ} (hd : 0<d) : 1+(1/3 : ℝ)^(1+d) ≤ center d := by
  let A : Finset (ℕ × ℕ) := {(1,1),(3,1)}
  have h := (summable_center hd).sum_le_tsum A (fun z _ => by
    unfold aTerm;split_ifs <;> first | exact rpow_nonneg (weight_nonneg _) _ | exact le_rfl)
  simpa [A,aTerm,primitive,weight,center] using h

theorem support_open {d : ℝ} (hd : 0<d) {V : Set ℝ} (hv : IsOpen V) :
    0<(ThetaPrimeLaw.haarLaw (ThetaHardyPowerPrimeLaw.markL1 hd) : Measure ℝ) V ↔ ∃ x : G, mark d x ∈ V := by
  rw [ThetaHardyPowerLawSymmetry.law_eq hd,Measure.map_apply (ThetaHardyPowerFunction.continuous_mark hd).measurable hv.measurableSet]
  let : Measure.IsOpenPosMeasure haar := by unfold haar;infer_instance
  exact (hv.preimage (continuous_mark hd)).measure_pos_iff haar

#print axioms points
#print axioms separation
#print axioms support_open
end Arxiv.«2501.03234».ThetaHardyPowerIdentity
