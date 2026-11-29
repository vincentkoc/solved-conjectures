import ThetaPredictionProductBounds
import ThetaConductorTailCertificate

/-! A rational certificate for the sharp prediction constant. -/
namespace Arxiv.«2501.03234».ThetaPredictionConstantCertificate
open Finset Real ThetaConductorFactorProduct ThetaConductorProductCertificate
open ThetaPredictionEulerFactors ThetaPredictionProductBounds ThetaPrimeDivisibleMass ThetaPrimeConductorProduct
noncomputable section

def weight (x : ℚ) := 1+((1+1/(x^2-1))^2/ThetaConductorTailCertificate.H x)*
    ((1-1/(x-1)^2)/x^2+1/(x^2*(x^2-1)))

def rationalProduct : ℕ → ℚ
  | 0 => 1
  | n+1 => rationalProduct n*(if included n then weight n else 1)

theorem cast_weight (t : OddPrime) : (weight (t.val:ℚ):ℝ)=factor t := by
  dsimp only [weight,ThetaConductorTailCertificate.H,factor,ThetaOddPrimorialModel.minimum,
    ThetaPrimitiveConductorCount.factor,ThetaRamificationRatio.ratio,ThetaRamifiedEulerFactors.ramValue,ThetaLocalConductorFactor.factor]
  push_cast;ring

theorem finite (N : ℕ) : (rationalProduct N:ℝ)=block (cutoff N) := by
  have F (n : ℕ) : ∏ i∈range n,((if included i then weight (i:ℚ) else 1:ℚ):ℝ)=(rationalProduct n:ℝ) := by
    induction n with
    | zero => simp [rationalProduct]
    | succ n ih => rw [prod_range_succ,ih,rationalProduct,Rat.cast_mul]
  rw [←F]
  unfold block cutoff
  rw [prod_congr rfl (g:=fun i : OddPrime => (weight (i.val:ℚ):ℝ)) (fun t _ => (cast_weight t).symm)]
  rw [prod_subtype_eq_prod_filter (s:=range N) (fun i : ℕ => (weight (i:ℚ):ℝ)),prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases e : included i
  · simp [e,show i.Prime ∧ 3 ≤ i from e]
  · simp [e,show ¬(i.Prime ∧ 3 ≤ i) from e]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem certificate : (11527/10000:ℚ)<rationalProduct 257 ∧ rationalProduct 257<(11528/10000:ℚ) := by decide +kernel

theorem original : 3145/1000<constantSum ∧ constantSum<3165/1000 := by
  let s := cutoff 257
  have F : (11527/10000:ℝ)<block s ∧ block s<(11528/10000:ℝ) := by
    change (11527/10000:ℝ)<block (cutoff 257) ∧ block (cutoff 257)<(11528/10000:ℝ)
    rw [←ThetaPredictionConstantCertificate.finite]
    have L : ((11527/10000:ℚ):ℝ)<(rationalProduct 257:ℝ) := Rat.cast_lt.mpr certificate.1
    have U : (rationalProduct 257:ℝ)<((11528/10000:ℚ):ℝ) := Rat.cast_lt.mpr certificate.2
    push_cast at L U
    exact ⟨L,U⟩
  have E := enclosure (by decide : 1<256) s (fun t ht => mem_subtype.mpr (mem_range.mpr (by omega)))
  have K := ThetaPrimeProductNumerical.original
  have H := ThetaConductorModelCutoff.const_pos
  have low := (le_div_iff₀ H).mp E.1
  have high := (div_le_iff₀ H).mp E.2
  norm_num at high
  constructor
  · have A := mul_lt_mul_of_pos_right F.1 H
    have B := mul_lt_mul_of_pos_left K.1 (by norm_num : (0:ℝ)<11527/10000)
    nlinarith only [A,B,low]
  · have A := mul_lt_mul_of_pos_right F.2 H
    have B := mul_lt_mul_of_pos_left K.2 (by norm_num : (0:ℝ)<11528/10000)
    nlinarith only [A,B,high]

#print axioms certificate
#print axioms original
end
end Arxiv.«2501.03234».ThetaPredictionConstantCertificate
