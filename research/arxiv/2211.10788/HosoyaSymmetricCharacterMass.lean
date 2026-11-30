import HosoyaSymmetricTowerMass
import HosoyaOddWeightedSurvival
import HosoyaOddQuadraticForms

/-! Character-weighted mass of equality in both directions of a prime-power tower. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Finset OddHosoyaAction PrimaryObstructions Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

theorem symmetric_weighted (A : PrimeAverage) {l : ℕ} [Fact l.Prime] (odd : Odd l) (r : ℕ) :
    let h := dvd_pow_self l (Nat.succ_ne_zero r)
    uniform (Motion (l^(r+1))) (fun M => slopeChar h M*motionAgreement l (r+1) M)=
      -2*truncMass l (r+1) := by
  intro h
  let W := fun M : Motion (l^(r+1)) => slopeChar h M * motionSurvival l (r+1) M
  have eq : (fun M => slopeChar h M*motionAgreement l (r+1) M)=
      W + (fun M => W (exchange _ M)) - slopeChar h := by
    funext M
    change _=W M+W (exchange _ M)-slopeChar h M
    rw [agreement_score]
    change _=slopeChar h M*motionSurvival _ _ M+
      slopeChar h M*motionSurvival _ _ (exchange _ M)-slopeChar h M
    ring
  have perm : uniform _ (fun M => W (exchange _ M))=uniform _ W := by
    change (∑ M,W (exchange _ M))/_=(∑ M,W M)/_
    rw [Equiv.sum_comp]
  have low : uniform _ W= -truncMass l (r+1) := weighted_survival odd r A
  rw [eq,map_sub,map_add,perm,low,slope_char_zero odd h]
  ring

theorem sign_half {n : ℕ} [NeZero n] (h5 : 5∣n) (h11 : 11∣n) (W : Motion n → ℝ) :
    uniform _ (fun M => if signProduct h5 h11 M=1 then W M else 0)=
      (uniform _ W+uniform _ (fun M => (signProduct h5 h11 M:ℝ)*W M))/2 := by
  let C := fun M : Motion n => ((signProduct h5 h11 M:ℝ)*W M)
  have eq : (fun M => if signProduct h5 h11 M=1 then W M else 0)=(1/2:ℝ) • (W+C) := by
    funext M
    rcases signProduct_cases h5 h11 M with pos|neg
    · simp [C,pos,Pi.smul_apply,smul_eq_mul];ring
    · simp [C,neg,Pi.smul_apply,smul_eq_mul]
  rw [eq,map_smul,map_add]
  change (1/2:ℝ)*(uniform _ W+uniform _ C)=(uniform _ W+uniform _ C)/2
  ring

#print axioms symmetric_weighted
#print axioms sign_half
end
end Arxiv.«2211.10788».AlmostPrimeSupport
