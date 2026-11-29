import ThetaConductorModelMean
import ThetaPrimeProductNumerical

/-! A rational certificate for the leading coefficient of the full variance tail. -/
namespace Arxiv.«2501.03234».ThetaConductorTailCertificate
open Finset Real ThetaConductorFactorProduct ThetaConductorProductCertificate
open ThetaConductorDivisibilityFactors ThetaConductorModelMean ThetaFiniteConductorMean
noncomputable section

def H (x : ℚ) := (1+3/x^2+1/x^4)/(1-1/x^2)^3+x^2/((x-1)^2*(x^2-1)^2)
def weight (x : ℚ) := 1-1/x+((1+1/(x^2-1))^2/H x)*(1/x-1/(x^2*(x-1)))

def rationalProduct : ℕ → ℚ
  | 0 => 1
  | n+1 => rationalProduct n*(if included n then weight n else 1)

theorem cast_weight (t : OddPrime) : (weight (t.val:ℚ):ℝ)=expected t := by
  rw [alternative]
  dsimp only [weight,H,ThetaRamificationRatio.ratio,ThetaRamifiedEulerFactors.ramValue,ThetaLocalConductorFactor.factor]
  push_cast;ring

theorem finite (N : ℕ) : (rationalProduct N:ℝ)=value (cutoff N) := by
  have F (n : ℕ) : ∏ i∈range n,((if included i then weight (i:ℚ) else 1:ℚ):ℝ)=(rationalProduct n:ℝ) := by
    induction n with
    | zero => simp [rationalProduct]
    | succ n ih => rw [prod_range_succ,ih,rationalProduct,Rat.cast_mul]
  rw [←F]
  unfold ThetaFiniteConductorMean.value cutoff
  rw [prod_congr rfl (g:=fun i : OddPrime => (weight (i.val:ℚ):ℝ)) (fun t _ => (cast_weight t).symm)]
  rw [prod_subtype_eq_prod_filter (s:=range N) (fun i : ℕ => (weight (i:ℚ):ℝ)),prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases e : included i
  · simp [e,show i.Prime ∧ 3 ≤ i from e]
  · simp [e,show ¬(i.Prime ∧ 3 ≤ i) from e]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem certificate : (79605/100000:ℚ)<rationalProduct 257 ∧ rationalProduct 257<(79606/100000:ℚ) := by decide +kernel

theorem original : 1085/1000<coefficient ∧ coefficient<1089/1000 := by
  let s := cutoff 257
  have F : (79605/100000:ℝ)<value s ∧ value s<(79606/100000:ℝ) := by
    change (79605/100000:ℝ)<value (cutoff 257) ∧ value (cutoff 257)<(79606/100000:ℝ)
    rw [←ThetaConductorTailCertificate.finite]
    have L : (((79605/100000:ℚ):ℝ))<(rationalProduct 257:ℝ) := Rat.cast_lt.mpr certificate.1
    have U : (rationalProduct 257:ℝ)<((79606/100000:ℚ):ℝ) := Rat.cast_lt.mpr certificate.2
    push_cast at L U
    exact ⟨L,U⟩
  have P := ThetaMeanConductorProduct.enclosure (Y:=256) (by decide) s (fun t ht => mem_subtype.mpr (mem_range.mpr (by omega)))
  have K := ThetaPrimeProductNumerical.original
  have l : (79605/100000:ℝ)-16/256^2<ThetaMeanConductorProduct.productValue := by
    change value s-16/((256:ℕ):ℝ)^2≤ThetaMeanConductorProduct.productValue ∧ _ at P
    norm_num at P;linarith only [P.1,F.1]
  have u := P.2.trans_lt F.2
  have hL : (0:ℝ)<79605/100000-16/256^2 := by norm_num
  dsimp only [coefficient]
  constructor
  · have A := mul_lt_mul_of_pos_right K.1 (hL.trans l)
    have B := mul_lt_mul_of_pos_left l (by norm_num : (0:ℝ)<2729/1000)
    nlinarith only [A,B]
  · have A := mul_lt_mul_of_pos_right K.2 (hL.trans l)
    have B := mul_lt_mul_of_pos_left u (by norm_num : (0:ℝ)<2734/1000)
    nlinarith only [A,B]

#print axioms certificate
#print axioms original
end
end Arxiv.«2501.03234».ThetaConductorTailCertificate
