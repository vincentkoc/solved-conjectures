import WieferichMassLower
import Mathlib.Data.Nat.Choose.Factorization

/-! An elementary budget for the logarithms of small prime divisors. -/
namespace WieferichPrime.BaseDensity
open Finset Real

theorem prime_log_budget {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ p ∈ Y.primesLE, log (p:ℝ)/p ≤ 2*log Y := by
  let f (p : ℕ) := (Y.factorial.factorization p : ℝ) * log p
  have hfac : (∑ p ∈ Y.factorial.primeFactors, f p) = log (Y.factorial:ℝ) := by
    have prod := Nat.prod_primeFactors_pow_factorization Y.factorial_ne_zero
    have e := congrArg (fun n : ℕ => log (n:ℝ)) prod
    push_cast at e
    rw [Real.log_prod] at e
    · simpa [f,Real.log_pow] using e.symm
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have sub : Y.primesLE ⊆ Y.factorial.primeFactors := by
    intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_factorial prime.pos le,Y.factorial_ne_zero⟩
  have bound := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun p hp _ => by
    dsimp [f]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))
  have each (p : ℕ) (hp : p ∈ Y.primesLE) : (Y:ℝ)*(log p/p) ≤ 2*f p := by
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    have fac : Y/p ≤ Y.factorial.factorization p := by
      rw [Nat.factorization_factorial prime (show Nat.log p Y < Nat.log p Y+2 by omega)]
      simpa using (single_le_sum (f:=fun i => Y/p^i) (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p Y+2) by simp))
    have divpos : 1 ≤ Y/p := (Nat.le_div_iff_mul_le prime.pos).2 (by simpa)
    have lt := Nat.mod_lt Y prime.pos
    have eqn := Nat.div_add_mod Y p
    have b : Y ≤ 2*((Y/p)*p) := by
      have t : p ≤ p*(Y/p) := by simpa using Nat.mul_le_mul_left p divpos
      rw [Nat.mul_comm (Y/p) p]
      omega
    have b' : (Y:ℝ) ≤ 2*((Y.factorial.factorization p:ℝ)*p) := by
      exact_mod_cast b.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p fac))
    have pos : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have lp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast prime.one_lt.le)
    dsimp [f]
    calc (Y:ℝ)*(log p/p) ≤ (2*((Y.factorial.factorization p:ℝ)*p))*(log p/p) :=
           mul_le_mul_of_nonneg_right b' (div_nonneg lp pos.le)
         _ = _ := by field_simp
  have hsum := sum_le_sum (s:=Y.primesLE) each
  rw [←mul_sum,←mul_sum] at hsum
  rw [hfac] at bound
  have lfac := Real.log_le_log (show 0<(Y.factorial:ℝ) by exact_mod_cast Y.factorial_pos)
    (show (Y.factorial:ℝ) ≤ (Y:ℝ)^Y by exact_mod_cast Nat.factorial_le_pow Y)
  rw [Real.log_pow] at lfac
  apply (le_of_mul_le_mul_left (a:=(Y:ℝ)) (by nlinarith only [hsum,bound,lfac]) (by exact_mod_cast (show 0<Y by omega)))

#print axioms WieferichPrime.BaseDensity.prime_log_budget
end WieferichPrime.BaseDensity
