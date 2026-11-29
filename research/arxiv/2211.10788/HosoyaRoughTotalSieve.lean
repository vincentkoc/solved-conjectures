import HosoyaRoughCofactorCount
import HosoyaRoughPeriodProduct

/-! Uniform count of the large prime factors entering the return period. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

theorem total_sieve_bound {Z T K z : ℕ} (hK : 4≤K) (hkZ : K≤Z)
    (hz : 1<z) (ht : z+1≤T) (hy : (z^8)^4*K≤Z) :
    (totalFactors Z T K:ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
      600*averageConstant*Z*(1+Real.log K) := by
  classical
  have seteq : range (K+1)=insert 0 (Icc 1 K) := by ext k;simp;omega
  have eq : totalFactors Z T K = ∑ k∈Icc 1 K,(largeShiftFactors Z T k).card := by
    rw [totalFactors,seteq,sum_insert (by simp)]
    simp [largeShiftFactors]
  have h (k : ℕ) (mem : k∈Icc 1 K) :
      ((largeShiftFactors Z T k).card:ℝ)*(Real.log ((z:ℝ)+1))^2 ≤
        (600*(Z:ℝ))*(cofactorWeight K k*(k:ℝ)⁻¹) := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    have top := (Nat.mul_le_mul_left ((z^8)^4) hi).trans hy
    have S := large_shift_factor_bound lo hi hK hz ht (Nat.le_succ_of_le ((Nat.le_div_iff_mul_le lo).mpr top))
    have floor := (Nat.cast_div_le (α:=ℝ) (m:=Z) (n:=k))
    have kr : 0<(k:ℝ) := by exact_mod_cast lo
    have zk : (1:ℝ) ≤ Z/k := (one_le_div kr).mpr (by exact_mod_cast hi.trans hkZ)
    have sz : (↑(Z/k+1):ℝ) ≤ 2*((Z:ℝ)/k) := by push_cast;linarith only [floor,zk]
    have wt : 0 ≤ cofactorWeight K k := by
      apply prod_nonneg;intro q _
      split <;> positivity
    exact S.trans ((mul_le_mul_of_nonneg_left sz (by positivity : 0≤300*cofactorWeight K k)).trans_eq (by ring))
  rw [eq,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ k∈Icc 1 K,(600*(Z:ℝ))*(cofactorWeight K k*(k:ℝ)⁻¹) := sum_le_sum h
    _ = _ := (mul_sum ..).symm
    (600*(Z:ℝ))*(∑ k∈Icc 1 K,cofactorWeight K k*(k:ℝ)⁻¹) ≤ _ :=
      (mul_le_mul_of_nonneg_left (harmonic_weight_bound K) (by positivity : 0≤600*(Z:ℝ))).trans_eq (by ring)

#print axioms total_sieve_bound
end Arxiv.«2211.10788».RoughReturns
