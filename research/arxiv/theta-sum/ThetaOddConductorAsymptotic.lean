import ThetaMixedConductorAmplitude
import ThetaRamificationRatio
import ThetaRamifiedPopulationCorrection

/-! The conductor-by-conductor asymptotic for the theta variance, with every odd local factor. -/
namespace Arxiv.«2501.03234».ThetaOddConductorAsymptotic
open Finset Filter Real ThetaRamifiedCharacterMean ThetaMixedEulerProduct ThetaRamificationRatio
open ThetaRamifiedPopulationCorrection ThetaPrimeConductorProduct ThetaAllConductorEnergy
noncomputable section

def prediction (q : ℕ) := constant*adjustment q*correction q

theorem original {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,Odd q →
    |(q:ℝ)^2*energy q-prediction q|≤ε := by
  let D := 8/π^2*productValue
  have hπ : 0<π^2 := sq_pos_of_pos pi_pos
  have v := (law_bounds 1).1.trans (law_bounds 1).2
  have d : 0<D := mul_pos (div_pos (by norm_num) hπ) (zero_lt_one.trans_le v)
  have h₁ : 0<ε/2 := by positivity
  filter_upwards [ThetaMixedConductorAmplitude.layer h₁,ThetaRamifiedPopulationCorrection.original
    (div_pos h₁ d)] with q hA hB
  intro ho
  have A := hA ho
  have B := hB ho
  let L := 8/π^2*law q
  have l₀ : 0≤L := mul_nonneg (by positivity) (zero_le_one.trans (law_bounds q).1)
  have l : L≤D := mul_le_mul_of_nonneg_left (law_bounds q).2 (by positivity)
  have E : prediction q=L*correction q := by
    dsimp only [prediction,constant,L]
    rw [ThetaRamificationRatio.original ho.pos.ne']
    ring
  have P : 16/π^2*pop q*law q-prediction q=L*(2*pop q-correction q) := by rw [E];dsimp only [L];ring
  have H := abs_sub_le ((q:ℝ)^2*energy q) (16/π^2*pop q*law q) (prediction q)
  rw [P,abs_mul,abs_of_nonneg l₀] at H
  have V := mul_le_mul l B (abs_nonneg _) d.le
  rw [mul_comm D,div_mul_cancel₀ _ d.ne'] at V
  linarith only [A,H,V]

theorem odd_limit : Tendsto (fun q : ℕ => (q:ℝ)^2*energy q-prediction q)
    (atTop ⊓ Filter.principal {q : ℕ | Odd q}) (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε : 0<ε/2 := by positivity
  filter_upwards [((original hε).filter_mono inf_le_left),
    (show ∀ᶠ q : ℕ in atTop ⊓ Filter.principal {q : ℕ | Odd q},Odd q from
      (Filter.eventually_principal.mpr fun _ h => h).filter_mono inf_le_right)] with q h ho
  rw [Real.dist_eq,sub_zero]
  exact (h ho).trans_lt (by linarith)

#print axioms original
#print axioms odd_limit
end
end Arxiv.«2501.03234».ThetaOddConductorAsymptotic
