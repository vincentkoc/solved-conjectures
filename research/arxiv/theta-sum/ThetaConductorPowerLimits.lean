import ThetaOddConductorAsymptotic

/-! The parity-completed asymptotic and the limits on all odd prime-power towers. -/
namespace Arxiv.«2501.03234».ThetaConductorPowerLimits
open Finset Filter Real ThetaOddConductorAsymptotic ThetaRamificationRatio
open ThetaRamifiedPopulationCorrection ThetaPrimeConductorProduct ThetaAllConductorEnergy
open ThetaConductorFactorProduct ThetaSpectralVariance ThetaConductorLayerLower
noncomputable section

theorem even_zero {q : ℕ} (ho : ¬Odd q) : energy q=0 := by
  by_cases h : q=0
  · simp [energy,h]
  let : NeZero q := ⟨h⟩
  rw [at_level]
  apply sum_eq_zero
  intro u hu
  have hc : u.character.conductor=q := u.primitive.trans (mem_layer hu)
  simp [Mode.mass,ThetaLevelCoefficients.value,hc,ho]

def model (q : ℕ) := if Odd q then prediction q else 0

theorem all : Tendsto (fun q : ℕ => (q:ℝ)^2*energy q-model q) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ThetaOddConductorAsymptotic.original (show 0<ε/2 by positivity)] with q h
  rw [Real.dist_eq,sub_zero]
  by_cases ho : Odd q
  · simpa only [model,if_pos ho] using (h ho).trans_lt (by linarith : ε/2<ε)
  · simpa [model,ho,even_zero ho] using he

theorem prime_power_model (t : OddPrime) {n : ℕ} (hn : 2≤n) : model (t.val^n)=constant*ratio t := by
  have hodd : Odd t.val := t.property.1.odd_of_ne_two (by have := t.property.2;omega)
  have hn₀ : n≠0 := by omega
  have divs : divisors (t.val^n)={t} := by
    ext u
    simp only [divisors,mem_subtype,Nat.primeFactors_prime_pow hn₀ t.property.1,mem_singleton]
    exact Subtype.val_inj
  simp [model,hodd.pow,prediction,adjustment,divs,correction,Nat.primeFactors_prime_pow hn₀ t.property.1,
    ThetaExactPrimitivePopulation.localFactor,Nat.factorization_pow_self t.property.1,(show n≠1 by omega)]

theorem powers (t : OddPrime) :
    Tendsto (fun n : ℕ => ((t.val^n:ℕ):ℝ)^2*energy (t.val^n)) atTop (nhds (constant*ratio t)) := by
  have T := all.comp (tendsto_pow_atTop_atTop_of_one_lt t.property.1.one_lt)
  have C : Tendsto (fun n : ℕ => model (t.val^n)) atTop (nhds (constant*ratio t)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono (fun n hn => (prime_power_model t hn).symm))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using T.add C

#print axioms even_zero
#print axioms all
#print axioms powers
end
end Arxiv.«2501.03234».ThetaConductorPowerLimits
