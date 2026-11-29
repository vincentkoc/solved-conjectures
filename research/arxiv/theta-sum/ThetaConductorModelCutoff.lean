import ThetaConductorDivisibilityFactors
import ThetaProductEnclosure

/-! A uniform finite-prime approximation to the model, with an explicit reciprocal cutoff error. -/
namespace Arxiv.«2501.03234».ThetaConductorModelCutoff
open Finset Filter Real ThetaConductorFactorProduct ThetaConductorDivisibilityFactors
open ThetaOddConductorAsymptotic ThetaRamificationRatio ThetaConductorPowerLimits ThetaPrimeConductorProduct
noncomputable section

def block (s : Finset OddPrime) (n : ℕ) := ∏ t∈s,localWeight t n
def approx (s : Finset OddPrime) (n : ℕ) := if Odd n then constant*block s n else 0

theorem const_pos : 0<constant := ThetaConductorLowerEnvelope.positive.trans ThetaConductorExtrema.distinct

theorem block_bounds (s : Finset OddPrime) (n : ℕ) : 0≤block s n ∧ block s n≤1 :=
  ⟨prod_nonneg (fun t _ => (bounds t n).1),prod_le_one (fun t _ => (bounds t n).1) (fun t _ => (bounds t n).2)⟩

theorem difference (s : Finset OddPrime) (n : ℕ) :
    1-block s n≤∑ t∈s,16/(t.val:ℝ)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [block]
  | insert t s ht ih =>
    rw [block,prod_insert ht,sum_insert ht]
    have b := mul_le_of_le_one_right (sub_nonneg.mpr (bounds t n).2) (block_bounds s n).2
    change (1-localWeight t n)*(∏ j∈s,localWeight j n)≤1-localWeight t n at b
    dsimp only [block] at ih
    linarith only [ih,b,deficit t n]

theorem enlargement (s : Finset OddPrime) {n : ℕ} (ho : Odd n) :
    prediction n=constant*block (s∪divisors n) n := by
  rw [ThetaOddPrimorialModel.combined ho]
  congr 1
  calc
    _ = ∏ t∈divisors n,localWeight t n := prod_congr rfl fun t ht =>
      (at_divisor ho.pos.ne' t ((mem_divisors ho.pos.ne' t).mp ht)).symm
    _ = _ := by
      apply prod_subset subset_union_right
      intro t _ ht
      have hd : ¬t.val∣n := fun h => ht ((mem_divisors ho.pos.ne' t).mpr h)
      have h₂ : ¬t.val^2∣n := fun h => hd ((dvd_pow_self _ (by decide : 2≠0)).trans h)
      simp [localWeight,hd,h₂]

theorem uniform {Y : ℕ} (hY : 0<Y) (s : Finset OddPrime) (hs : ∀ t : OddPrime,t.val≤Y → t∈s) (n : ℕ) :
    0≤approx s n-model n ∧ approx s n-model n≤(16*constant)/(Y:ℝ) := by
  have hK := const_pos
  by_cases ho : Odd n
  · rw [approx,model,if_pos ho,if_pos ho,enlargement s ho]
    let u := (s∪divisors n)\s
    have e : block u n*block s n=block (s∪divisors n) n := prod_sdiff subset_union_left
    have b := block_bounds s n
    have U := block_bounds u n
    have H := ThetaProductEnclosure.reciprocal hY u (fun t ht => lt_of_not_ge (fun h => (mem_sdiff.mp ht).2 (hs t h)))
    have F : (∑ t∈u,16/(t.val:ℝ)^2)≤16/(Y:ℝ) := by
      simpa only [div_eq_mul_inv,one_mul,mul_sum] using mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤16)
    have D := (difference u n).trans F
    rw [←e,show constant*block s n-constant*(block u n*block s n)=constant*((1-block u n)*block s n) by ring]
    constructor
    · exact mul_nonneg hK.le (mul_nonneg (sub_nonneg.mpr U.2) b.1)
    · apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sub_nonneg.mpr U.2) b.2).trans D) hK.le).trans_eq
      ring
  · simp only [approx,model,if_neg ho,sub_self,le_refl,true_and]
    positivity

#print axioms difference
#print axioms enlargement
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaConductorModelCutoff
