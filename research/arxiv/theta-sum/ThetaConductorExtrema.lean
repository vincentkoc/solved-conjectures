import ThetaConductorLowerEnvelope

/-! The two sharp conductor constants and their different Euler products. -/
namespace Arxiv.«2501.03234».ThetaConductorExtrema
open Finset Filter Real ThetaConductorLowerEnvelope ThetaConductorUpperEnvelope
open ThetaRamifiedEulerFactors (ramValue)
open ThetaOddConductorAsymptotic (prediction)
open ThetaRamificationRatio ThetaConductorFactorProduct
open ThetaOddPrimorialModel ThetaAllConductorEnergy ThetaPrimeConductorProduct
noncomputable section

theorem lower_product : endpoint=8/π^2*∏' t : OddPrime,ramValue t^2*ThetaPrimitiveConductorCount.factor t.val := by
  have H := ThetaConductorFactorProduct.product.hasProd.mul ThetaConductorLowerEnvelope.product
  have E (t : OddPrime) : ThetaLocalConductorFactor.factor t.val*minimum t =
      ramValue t^2*ThetaPrimitiveConductorCount.factor t.val := by
    have b := (ThetaMixedEulerProduct.ram_bounds t).1.trans (ThetaMixedEulerProduct.ram_bounds t).2
    dsimp only [minimum,ratio]
    field_simp [(zero_lt_one.trans_le b).ne']
  have e : HasProd (fun t : OddPrime => ramValue t^2*ThetaPrimitiveConductorCount.factor t.val)
      (productValue*∏' t : OddPrime,minimum t) := by simpa only [Pi.mul_apply,E,productValue] using H
  rw [endpoint,constant,mul_assoc,e.tprod_eq]

theorem distinct : endpoint<constant := by
  let t : OddPrime := ⟨3,by decide⟩
  have h := below (odd ({t} : Finset OddPrime))
  rw [←show ThetaConductorPowerLimits.model (level {t})=prediction (level {t}) by simp [ThetaConductorPowerLimits.model,odd],realize] at h
  have b : minimum t=18/37 := by norm_num [minimum,t,ratio,ramValue,ThetaPrimitiveConductorCount.factor,ThetaLocalConductorFactor.factor]
  simp only [prod_singleton,b] at h
  have H := ThetaConductorLowerEnvelope.positive
  linarith only [h,H]

theorem original :
    0<endpoint ∧ endpoint<constant ∧ liminf (fun q : ℕ => (q:ℝ)^2*energy q) odds=endpoint ∧
      limsup (fun q : ℕ => (q:ℝ)^2*energy q) atTop=constant :=
  ⟨ThetaConductorLowerEnvelope.positive,distinct,ThetaConductorLowerEnvelope.sharp,ThetaConductorUpperEnvelope.sharp⟩

#print axioms lower_product
#print axioms distinct
#print axioms original
end
end Arxiv.«2501.03234».ThetaConductorExtrema
