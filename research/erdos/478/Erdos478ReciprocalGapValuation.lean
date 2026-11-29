import Erdos478RationalStartNorm
import Erdos478ValuationLogBudget
import Erdos478MaximalPrimeMean

/-! Weighting a lifted collision by the reciprocal of its actual gap cancels the polynomial degree. -/
namespace Erdos478.AnchoredMass
open Finset Real RationalStarts
noncomputable section

def numerators (T : ℕ) := Icc (-(2*(T:ℤ))) (2*(T:ℤ))

theorem mem_numerators {T : ℕ} {x : ℤ} : x∈numerators T ↔ x.natAbs≤2*T := by
  rw [numerators,mem_Icc,←abs_le,←Int.natCast_natAbs]
  exact_mod_cast Iff.rfl

theorem numerator_count (T : ℕ) : (numerators T).card=4*T+1 := by
  rw [numerators,Int.card_Icc]
  omega

def gapWeight (p k b : ℕ) (x : ℤ) : ℝ := ((RationalStarts.norm k x b).factorization p:ℝ)/k

theorem gap_weight_nonneg (p k b : ℕ) (x : ℤ) : 0≤gapWeight p k b x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem one_gap_prime_cost (primes : Finset ℕ) {k b T : ℕ} (hk : 2≤k) (hb : 0<b)
    (budget : b*k≤T) {x : ℤ} (hx : x∈numerators T) :
    ∑ p∈primes,gapWeight p k b x*log p≤log (6*((T:ℝ)+1)) := by
  let N := RationalStarts.norm k x b
  have nz : 0<N := norm_pos hk x hb
  have box : x.natAbs+b*k≤3*(T+1) := by have := mem_numerators.mp hx;omega
  have two : 2≤2^k := (show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have bound : N≤(6*(T+1))^k := by
    apply (norm_le k x b (by omega)).trans
    calc _ ≤ 2^k*(3*(T+1))^k := Nat.mul_le_mul two (Nat.pow_le_pow_left box k)
         _ = _ := by rw [←mul_pow];ring
  have logbound := log_le_log (by exact_mod_cast nz : (0:ℝ)<N) (Nat.cast_le.mpr bound)
  push_cast at logbound
  rw [log_pow] at logbound
  have eq (p : ℕ) : gapWeight p k b x*log p=((N.factorization p:ℝ)*log p)/k := by
    unfold gapWeight;dsimp [N];ring
  simp_rw [eq]
  rw [←sum_div,div_le_iff₀ (show (0:ℝ)<k by exact_mod_cast (by omega : 0<k)),mul_comm]
  exact (PrimeSpacing.valuation_log_le primes N).trans logbound

#print axioms numerators
#print axioms mem_numerators
#print axioms numerator_count
#print axioms gapWeight
#print axioms gap_weight_nonneg
#print axioms one_gap_prime_cost
end
end Erdos478.AnchoredMass
