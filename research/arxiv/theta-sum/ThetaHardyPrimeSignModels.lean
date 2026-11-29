import ThetaHardyPrimeChargeLimits
import ThetaHardyModelScales

/-! Both signs have the same leading primitive count and reciprocal mass on the quantitative prime filter. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeSignModels
open ThetaHardyFullCharge ThetaHardyPredictionPolarity ThetaHardyHeightScale ThetaHardyQuarterLabels
open ThetaHardyPrimeExceptionFilter ThetaHardySignedLabelWeight ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass
open ThetaHardyExtremeCutoff

lemma small {p : ℕ} {t : ℝ} (ht : 1≤t) (h : 1<p) : cap p t<p := by
  have le := Nat.floor_mono (div_le_self (sqrt_nonneg (p:ℝ)) ht)
  rw [nat_floor_real_sqrt_eq_nat_sqrt] at le
  exact le.trans_lt (Nat.sqrt_lt_self h)

theorem models {t : ℝ} (ht : 1≤t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((selected p (cap p t) neg).card:ℝ)/(√(p:ℝ)*log p)) primes (𝓝 (1/(2*π^2*t))) ∧
    Tendsto (fun p : ℕ => mass (indicator p neg) (cap p t)/(log p)^2) primes (𝓝 (1/(8*π^2))) := by
  obtain ⟨C,W,_⟩ := ThetaHardyModelScales.rates top (show 0<t by linarith)
  obtain ⟨a,b⟩ := ThetaHardyPrimeChargeLimits.limits ht
  have cnt := (C.add (a.const_mul (signValue neg))).div_const 2
  have ms := (W.add (b.const_mul (signValue neg))).div_const 2
  simp only [mul_zero,add_zero] at cnt ms
  rw [show 1/(π^2*t)/2=1/(2*π^2*t) by ring] at cnt
  rw [show 1/(4*π^2)/2=1/(8*π^2) by ring] at ms
  constructor
  · apply cnt.congr'
    filter_upwards [odd] with p pr
    have E := ThetaHardyHalfIdentities.count pr.1 (small ht pr.1.one_lt) neg
    change (((labels (cap p t)).card:ℝ)/(√(p:ℝ)*log p)+signValue neg*(countCharge p (cap p t)/(√(p:ℝ)*log p)))/2=_
    rw [←mul_div_assoc,←add_div,←E]
    ring
  · apply ms.congr'
    filter_upwards [odd] with p pr
    have E := ThetaHardyHalfIdentities.mass_eq pr.1 (small ht pr.1.one_lt) neg
    change (ThetaHardyTotalLabelWeight.W (cap p t)/(log p)^2+signValue neg*(massCharge p (cap p t)/(log p)^2))/2=_
    rw [←mul_div_assoc,←add_div,←E]
    ring

end Arxiv.«2501.03234».ThetaHardyPrimeSignModels
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeSignModels.models
