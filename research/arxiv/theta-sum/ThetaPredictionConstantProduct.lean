import ThetaPrimeDivisibleMass
import Mathlib.NumberTheory.EulerProduct.Basic

/-! Euler factorization of the sharp period-budget constant. -/
namespace Arxiv.«2501.03234».ThetaPredictionConstantProduct
open Finset Filter Real ThetaPrimeDivisibleMass ThetaConductorPowerLimits ThetaPrimeConductorProduct
open ThetaPrimeMultipleStability ThetaConductorModelCutoff ThetaConductorDivisibilityFactors ThetaRamificationRatio
open ThetaConductorFactorProduct
noncomputable section

def normalized (n : ℕ) := cofactor n/constant

theorem local_mul (t : OddPrime) {m n : ℕ} (hc : m.Coprime n) :
    localWeight t (m*n)=localWeight t m*localWeight t n := by
  have side {a b : ℕ} (hd : ¬t.val∣a) : localWeight t (a*b)=localWeight t b ∧ localWeight t a=1 := by
    have c := t.property.1.coprime_iff_not_dvd.mpr hd
    have d : ¬t.val^2∣a := fun h => hd ((dvd_pow_self _ (by decide : 2≠0)).trans h)
    simp only [localWeight,c.dvd_mul_left,(c.pow_left 2).dvd_mul_left,if_neg hd,if_neg d,and_true]
  by_cases h : t.val∣m
  · have g : ¬t.val∣n := fun hn => (Nat.not_coprime_of_dvd_of_dvd t.property.1.one_lt h hn) hc
    have S := side (b:=m) g
    rw [Nat.mul_comm,S.1,S.2,mul_one]
  · have S := side (b:=n) h
    rw [S.1,S.2,one_mul]

theorem multiplicative {m n : ℕ} (hc : m.Coprime n) : normalized (m*n)=normalized m*normalized n := by
  classical
  by_cases ho : Odd m ∧ Odd n
  · let s := divisors m ∪ divisors n ∪ divisors (m*n)
    have a : divisors m⊆s := subset_union_left.trans subset_union_left
    have b : divisors n⊆s := subset_union_right.trans subset_union_left
    have c : divisors (m*n)⊆s := subset_union_right
    have E : block s (m*n)=block s m*block s n := by
      simp only [block,local_mul _ hc,prod_mul_distrib]
    unfold normalized cofactor
    rw [finite_model ho.1 a,finite_model ho.2 b,finite_model (ho.1.mul ho.2) c,E,Nat.cast_mul]
    field_simp [const_pos.ne']
  · have h : ¬Odd (m*n) := fun e => ho (Nat.odd_mul.mp e)
    rcases not_and_or.mp ho with a|b
    · simp [normalized,cofactor,model,h,a]
    · simp [normalized,cofactor,model,h,b]

theorem product :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ,normalized (p.val^e)) (constantSum/constant) := by
  have H : Summable normalized := ThetaPrimeDivisibleMass.summable.div_const _
  have norm : Summable (fun n => ‖normalized n‖) := by
    have eq : (fun n => ‖normalized n‖)=normalized := funext (fun n => Real.norm_of_nonneg (div_nonneg (cofactor_nonneg n) const_pos.le))
    rw [eq];exact H
  have E := EulerProduct.eulerProduct_hasProd (f:=normalized) (by simp [normalized,one,const_pos.ne'])
    (@multiplicative) norm (by simp [normalized,cofactor])
  simpa only [normalized,tsum_div_const,constantSum] using E

#print axioms multiplicative
#print axioms product
end
end Arxiv.«2501.03234».ThetaPredictionConstantProduct
