import Green51LogWeightedPrimes
import Green58LogWeightCorrection
import Green58WeightedProfileBudget

/-! An explicit elementary lower bound for the logarithmic weight of sieving primes. -/

namespace Green58FactorialLogMass
open Finset Real Green58WeightedProfileBudget
noncomputable section

theorem factorial_bound (Q : ℕ) :
    log (Q.factorial:ℝ) ≤ Q*(∑ p ∈ Q.primesLE, log p/(p-1)) := by
  have equal : Q.factorial.primeFactors=Q.primesLE := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp,hd⟩ => ⟨hp.dvd_factorial.mp hd.1,hp⟩,
      fun ⟨hl,hp⟩ => ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩⟩
  rw [← Green51PrimeTupleSpectra.log_factorial_factors Q, equal, mul_sum]
  apply sum_le_sum
  intro p h
  have hp := Nat.prime_of_mem_primesLE h
  have pp := hp.two_le
  have m := (Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred hp Q)).trans
    (Nat.div_mul_le_self Q (p-1))
  have d : (0:ℝ)<p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have vm : (Q.factorial.factorization p:ℝ)*((p:ℝ)-1) ≤ Q := by
    have e : ((p-1:ℕ):ℝ) = p-1 := by rw [Nat.cast_sub hp.one_le]; norm_num
    rw [← e]
    exact_mod_cast m
  rw [← mul_div_assoc]
  apply (le_div_iff₀ d).mpr
  calc
    _ = ((Q.factorial.factorization p:ℝ)*((p:ℝ)-1))*log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right vm (log_natCast_nonneg p)

theorem lower (Q : ℕ) (hQ : 1 ≤ Q) : log Q-5 ≤ logWeight Q := by
  have pos : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have stir := Stirling.le_log_factorial_stirling (n:=Q) (by omega)
  have c : 0 ≤ log (2*π) := log_nonneg (by linarith [Real.pi_gt_three])
  have f := factorial_bound Q
  have lower : log Q - 1 ≤ ∑ p ∈ Q.primesLE, log p/(p-1) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [stir, c, log_natCast_nonneg Q, f]
  have split : (∑ p ∈ Q.primesLE, log p/(p-1)) =
      logWeight Q + ∑ p ∈ Q.primesLE, log p/((p:ℝ)*(p-1)) := by
    rw [logWeight, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have pp : 1<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
    have h₀ : (p:ℝ) ≠ 0 := by linarith
    field_simp [h₁,h₀]
    ring
  have correction := Green58LogWeightCorrection.primes_correction Q hQ
  rw [split] at lower
  have last : 0 ≤ 1/sqrt (Q:ℝ) := by positivity
  linarith

#print axioms Green58FactorialLogMass.factorial_bound
#print axioms Green58FactorialLogMass.lower

end
end Green58FactorialLogMass
