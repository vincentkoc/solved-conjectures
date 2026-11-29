import ThetaPrimeMultipleStability

/-! Total variance carried by multiples of a large prime, including uniform control in the cofactor. -/
namespace Arxiv.«2501.03234».ThetaPrimeDivisibleMass
open Finset Filter Topology Real ThetaPrimeConductorProduct ThetaConductorPowerLimits ThetaAllConductorEnergy
open ThetaConductorModelCutoff ThetaConductorTailMeanTransfer ThetaPrimeAmplitudeLimit
open ThetaConductorFactorProduct
noncomputable section

def cofactor (n : ℕ) := model n/(n:ℝ)^2
def constantSum := ∑' n : ℕ,cofactor n
def multipleMass (p : ℕ) := ∑' n : ℕ,energy (n*p)

theorem model_nonneg (n : ℕ) : 0≤ model n := by
  by_cases h : Odd n
  · rw [ThetaPrimeMultipleStability.finite_model h (show ThetaRamificationRatio.divisors n⊆_ from Subset.rfl)]
    exact mul_nonneg const_pos.le (block_bounds _ _).1
  · simp [model,h]

theorem cofactor_nonneg (n : ℕ) : 0≤cofactor n := div_nonneg (model_nonneg n) (sq_nonneg _)
theorem reciprocal : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
theorem summable : Summable cofactor := by
  apply (reciprocal.mul_left constant).of_nonneg_of_le cofactor_nonneg
  intro n
  simpa [cofactor,div_eq_mul_inv] using mul_le_mul_of_nonneg_right (ThetaConductorUpperEnvelope.model_le n) (inv_nonneg.mpr (sq_nonneg (n:ℝ)))

theorem one : cofactor 1=constant := by
  have e : ThetaRamificationRatio.divisors 1=∅ := by ext t;simp [ThetaRamificationRatio.divisors,mem_subtype]
  simp [cofactor,model,ThetaOddConductorAsymptotic.prediction,ThetaRamificationRatio.adjustment,e,
    ThetaRamifiedPopulationCorrection.correction]

theorem positive : 0<constantSum := const_pos.trans_le (one ▸ summable.le_tsum 1 (fun n _ => cofactor_nonneg n))

theorem finite_mass {p : ℕ} (hp : 0<p) : Summable (fun n : ℕ => energy (n*p)) :=
  ThetaConductorModelMean.tail.1.comp_injective (fun _ _ h => Nat.eq_of_mul_eq_mul_right hp h)

theorem rows {ε : ℝ} (he : 0<ε) : ∀ᶠ p : ℕ in primes,∀ n : ℕ,
    |(p:ℝ)^2*energy (n*p)-cofactor n|≤ε*(1/(n:ℝ)^2) := by
  filter_upwards [ThetaPrimeMultipleStability.uniform he] with p H
  intro n
  by_cases h : n=0
  · simp [cofactor,h,energy]
  have hn := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero h)
  have P := H n (Nat.pos_of_ne_zero h)
  rw [Nat.cast_mul,mul_pow] at P
  have eq : (p:ℝ)^2*energy (n*p)-cofactor n=
      (((n:ℝ)^2*p^2)*energy (n*p)-model n)/(n:ℝ)^2 := by dsimp only [cofactor];field_simp
  rw [eq,abs_div,abs_of_pos (sq_pos_of_pos hn)]
  simpa only [div_eq_mul_inv,one_mul] using div_le_div_of_nonneg_right P (sq_nonneg (n:ℝ))

theorem original : Tendsto (fun p : ℕ => (p:ℝ)^2*multipleMass p) primes (𝓝 constantSum) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := 1+∑' n : ℕ,1/(n:ℝ)^2
  have h₀ : 0≤∑' n : ℕ,1/(n:ℝ)^2 := tsum_nonneg (fun _ => by positivity)
  have hB : 0<B := by dsimp [B];linarith
  have hd := div_pos he hB
  have prime : ∀ᶠ p in primes,p.Prime := (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  filter_upwards [rows hd,prime] with p H hp
  have F := (finite_mass hp.pos).mul_left ((p:ℝ)^2)
  have G := F.sub summable
  rw [Real.dist_eq,multipleMass,constantSum,←tsum_mul_left,←F.tsum_sub summable]
  calc
    _ ≤ ∑' n : ℕ,‖(p:ℝ)^2*energy (n*p)-cofactor n‖ := norm_tsum_le_tsum_norm G.norm
    _ ≤ ∑' n : ℕ,(ε/B)*(1/(n:ℝ)^2) := G.norm.tsum_le_tsum (fun n => H n) (reciprocal.mul_left _)
    _ < ε := by
      rw [tsum_mul_left]
      have e : ε/B*B=ε := div_mul_cancel₀ ε hB.ne'
      exact (mul_lt_mul_of_pos_left (show (∑' n : ℕ,1/(n:ℝ)^2)<B by dsimp [B];linarith) hd).trans_eq e

#print axioms rows
#print axioms positive
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeDivisibleMass
