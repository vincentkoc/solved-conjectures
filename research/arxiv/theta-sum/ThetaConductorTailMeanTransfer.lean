import ThetaConductorExtrema
import ThetaCesaroReciprocalTail
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Reduction of the full theta variance tail constant to an ordinary mean of the explicit conductor model. -/
namespace Arxiv.«2501.03234».ThetaConductorTailMeanTransfer
open Finset Filter Topology Real ThetaAllConductorEnergy ThetaReciprocalTailAbel ThetaConductorPowerLimits
open ThetaPrimeConductorProduct
noncomputable section

def mean (f : ℕ → ℝ) (X : ℕ) := (∑ n∈range X,f n)/(X:ℝ)
def scaled (q : ℕ) := (q:ℝ)*(q+1)*energy q

theorem energy_nonneg (q : ℕ) : 0≤energy q := by
  unfold energy;split_ifs
  · exact le_rfl
  · exact sum_nonneg (fun u _ => sq_nonneg _)

theorem small : Tendsto (fun q : ℕ => (q:ℝ)*energy q) atTop (𝓝 0) := by
  have C := ThetaConductorUpperEnvelope.ceiling (lt_add_one constant)
  have T := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (constant+1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero,Function.comp_def] using T)
    (.of_forall fun q => mul_nonneg (Nat.cast_nonneg q) (energy_nonneg q))
  filter_upwards [C,eventually_gt_atTop (0:ℕ)] with q h hq
  rw [←div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hq)]
  nlinarith only [h]

theorem model_error : Tendsto (fun q => scaled q-model q) atTop (𝓝 0) := by
  have H := all.add small
  rw [zero_add] at H
  apply H.congr (fun q => ?_)
  dsimp [scaled];ring

theorem transfer {C : ℝ} (hC : 0≤C) (h : Tendsto (mean model) atTop (𝓝 C)) :
    Summable energy ∧ Tendsto (fun Y : ℕ => (Y:ℝ)*∑' i : ℕ,energy (Y+i)) atTop (𝓝 C) := by
  have M : Tendsto (mean scaled) atTop (𝓝 C) := by
    have H := model_error.cesaro.add h
    rw [zero_add] at H
    apply H.congr (fun n => ?_)
    simp only [mean,sum_sub_distrib,div_eq_mul_inv];ring
  have H := ThetaCesaroReciprocalTail.original hC (fun q => show 0≤ scaled q by
    unfold scaled; exact mul_nonneg (by positivity) (energy_nonneg q)) M
  have E (q : ℕ) : scaled q*w q=energy q := by
    by_cases hq : q=0
    · simp [scaled,w,energy,hq]
    · have p : 0<(q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      unfold scaled w;field_simp
  simpa only [ThetaCesaroReciprocalTail.tail,E] using H

#print axioms small
#print axioms model_error
#print axioms transfer
end
end Arxiv.«2501.03234».ThetaConductorTailMeanTransfer
