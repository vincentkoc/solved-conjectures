import ThetaFullAmplitudeCutoff
import ThetaRationalProductMean
import ThetaPrimeConductorProgressions

/-! The Euler product for the limiting variance at prime conductors in the original prime theta residual. -/
namespace Arxiv.«2501.03234».ThetaPrimeConductorProduct
open Finset Filter Topology Real ThetaConductorFactorProduct ThetaPrimeAmplitudeLimit
open ThetaFinitePhaseApproximation ThetaPrimeCharacterRMS ThetaAllConductorEnergy
noncomputable section

def productValue : ℝ := ∏' t : OddPrime,ThetaLocalConductorFactor.factor t.val
def constant : ℝ := 8/π^2*productValue

theorem amplitude : Tendsto magnitude primes (𝓝 (4*sqrt productValue)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε : 0<ε/4 := by positivity
  have hf : Tendsto blockEnergy atTop (𝓝 productValue) := ThetaConductorFactorProduct.product.hasProd
  have H := (hf.sqrt.const_mul 4).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨s,hS,hV⟩ := ((ThetaFullAmplitudeCutoff.near hε).and H).exists
  rw [primes,eventually_inf_principal]
  filter_upwards [hS,ThetaRationalProductMean.original s hε] with p h₁ h₂
  intro hp
  let inst : Fact p.Prime := ⟨hp⟩
  rw [value,Real.dist_eq]
  have e : |4*sqrt (blockEnergy s)-4*sqrt productValue| < ε/4 := hV
  have A := @h₁ inst
  have B := @h₂ inst
  have C := abs_sub_le (rms (p:=p) ThetaPrimeAmplitudeModel.target) (rms (p:=p) (ThetaProductCutoff.finiteAmplitude s)) (4*sqrt (blockEnergy s))
  have D := abs_sub_le (rms (p:=p) ThetaPrimeAmplitudeModel.target) (4*sqrt (blockEnergy s)) (4*sqrt productValue)
  linarith only [A,B,C,D,e,he]

theorem original : Tendsto (fun q : ℕ => (q:ℝ)^2*energy q) primes (𝓝 constant) := by
  have H := (ThetaPrimeConductorLimit.ratio.mul (amplitude.pow 2)).div_const (2*π^2)
  have hv : 0≤productValue := zero_le_one.trans ThetaConductorFactorProduct.positive
  have he : (1:ℝ)*(4*sqrt productValue)^2/(2*π^2)=constant := by
    rw [mul_pow,Real.sq_sqrt hv,constant]
    ring
  rw [he] at H
  apply H.congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop (2:ℕ)] with p hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  exact (ThetaPrimeConductorLimit.exact_prime (Nat.Prime.odd_of_ne_two hpr hp.ne')).symm

theorem progression (hAP : ThetaNaturalPrimeMeans.ProgressionMangoldt) {m a : ℕ}
    (hm : 1 ≤ m) (ha : a.Coprime m) (hlt : a < m) :
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*ThetaLogTailWindow.total
      (ThetaSelectedPrimeReciprocal.selected (fun q => q%m=a) energy) Y) atTop (𝓝 (constant/m.totient)) := by
  obtain ⟨K,_,hK,hT⟩ := ThetaPrimeConductorProgressions.original hAP
  have eq := tendsto_nhds_unique hK original
  simpa [eq] using hT hm ha hlt

#print axioms amplitude
#print axioms original
#print axioms progression
end
end Arxiv.«2501.03234».ThetaPrimeConductorProduct
