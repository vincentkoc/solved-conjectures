import ThetaConductorPowerLimits

/-! The sharp upper envelope over the integers and the distinct limit on powers of three. -/
namespace Arxiv.«2501.03234».ThetaConductorUpperEnvelope
open Finset Filter Real ThetaOddConductorAsymptotic ThetaRamificationRatio
open ThetaRamifiedPopulationCorrection ThetaPrimeConductorProduct ThetaAllConductorEnergy
open ThetaConductorPowerLimits ThetaConductorFactorProduct ThetaPrimeAmplitudeLimit
noncomputable section

theorem model_le (q : ℕ) : model q≤constant := by
  have HK : 0≤constant := mul_nonneg (by positivity) (zero_le_one.trans
    ((ThetaMixedEulerProduct.law_bounds 1).1.trans (ThetaMixedEulerProduct.law_bounds 1).2))
  by_cases ho : Odd q
  · have A : adjustment q≤1 := prod_le_one (fun t _ => (ratio_bounds t).1.le) (fun t _ => (ratio_bounds t).2)
    have ha : 0≤adjustment q := prod_nonneg (fun t _ => (ratio_bounds t).1.le)
    have hφ : 0<(q.totient:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ho.pos))
    have P := ThetaExactPrimitivePopulation.upper ho
    rw [ThetaExactPrimitivePopulation.exact_product ho.pos] at P
    have C : correction q≤1 := le_of_mul_le_mul_right (by simpa [correction] using P : correction q*(q.totient:ℝ)^2≤1*(q.totient:ℝ)^2) hφ
    rw [model,if_pos ho,prediction]
    exact (mul_le_of_le_one_right (mul_nonneg HK ha) C).trans (mul_le_of_le_one_right HK A)
  · simpa only [model,if_neg ho] using HK

theorem ceiling {y : ℝ} (h : constant<y) : ∀ᶠ q : ℕ in atTop,(q:ℝ)^2*energy q<y := by
  have H := all.eventually_lt_const (show (0:ℝ)<y-constant by linarith)
  filter_upwards [H] with q hq
  linarith only [hq,model_le q]

theorem sharp : limsup (fun q : ℕ => (q:ℝ)^2*energy q) atTop=constant := by
  have C := isBoundedUnder_of_eventually_le ((ceiling (lt_add_one constant)).mono (fun q hq => hq.le))
  have N (q : ℕ) : 0≤(q:ℝ)^2*energy q := by
    apply mul_nonneg (sq_nonneg _)
    unfold energy;split_ifs
    · exact le_rfl
    · exact sum_nonneg (fun u _ => sq_nonneg _)
  have L := isCoboundedUnder_le_of_le (atTop : Filter ℕ) N
  apply le_antisymm ((limsup_le_iff L C).mpr (fun _ h => ceiling h))
  apply (le_limsup_iff L C).mpr
  intro y hy
  exact (ThetaPrimeConductorProduct.original.eventually_const_lt hy).frequently.filter_mono inf_le_left

theorem three : Tendsto (fun n : ℕ => ((3^n:ℕ):ℝ)^2*energy (3^n)) atTop (nhds (constant*(24/37))) := by
  let t : OddPrime := ⟨3,by decide⟩
  have e : ratio t=24/37 := by norm_num [t,ratio,ThetaRamifiedEulerFactors.ramValue,ThetaLocalConductorFactor.factor]
  simpa only [e,t] using powers t

#print axioms sharp
#print axioms three
end
end Arxiv.«2501.03234».ThetaConductorUpperEnvelope
