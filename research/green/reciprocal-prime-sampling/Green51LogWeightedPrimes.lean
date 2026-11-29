import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # An elementary logarithmic bound for reciprocal prime weights -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset Real
open scoped BigOperators

theorem log_factorial_factors (N : ℕ) :
    ∑ p∈N.factorial.primeFactors, (N.factorial.factorization p:ℝ)*log p = log (N.factorial:ℝ) := by
  let n := N.factorial
  have eq : (n:ℝ)=∏ p∈n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero
  change _=log (n:ℝ)
  conv_rhs => rw [eq,Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
  simp [n,Real.log_pow]

theorem first_multiple {p N : ℕ} (hp : p.Prime) : N/p≤N.factorial.factorization p := by
  let b := Nat.log p N+2
  rw [Nat.factorization_factorial hp (by dsimp [b]; omega : Nat.log p N<b)]
  have inc : 1∈Ico 1 b := mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩
  simpa only [pow_one] using single_le_sum (f:=fun i => N/p^i) (fun _ _ => Nat.zero_le _) inc

theorem harmonic_log_bound {N : ℕ} (pos : 0<N) :
    ∑ p∈N.primesLE, log (p:ℝ)/p ≤ 2*log N := by
  have fac (p : ℕ) (hp : p∈N.primesLE) :
      (N:ℝ)*(log p/p)≤2*((N.factorial.factorization p:ℝ)*log p) := by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have low := Nat.div_pos le pr.pos
    have cap := Nat.lt_mul_div_succ N pr.pos
    have upper : N≤2*(N/p)*p := by
      calc
        N ≤ p*(N/p+1) := cap.le
        _ ≤ p*(2*(N/p)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have ext : N≤2*(N.factorial.factorization p)*p := upper.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (first_multiple pr)))
    have re : (N:ℝ)≤(2*(N.factorial.factorization p:ℝ))*p := by exact_mod_cast ext
    have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
    have lg : 0≤log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pr.one_le)
    have u := (div_le_iff₀ pp).mpr re
    rw [show (N:ℝ)*(log p/p)=(N/p)*log p by ring]
    nlinarith only [mul_le_mul_of_nonneg_right u lg]
  have sub : N.primesLE ⊆ N.factorial.primeFactors := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos le,N.factorial_ne_zero⟩
  have extra := sum_le_sum_of_subset_of_nonneg (f:=fun p => (N.factorial.factorization p:ℝ)*log p) sub
    (fun p hp _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)))
  have logs := Real.log_le_log (by exact_mod_cast N.factorial_pos : 0<(N.factorial:ℝ))
    (show (N.factorial:ℝ)≤(N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
  rw [Real.log_pow] at logs
  rw [log_factorial_factors] at extra
  have total := sum_le_sum fac
  simp only [←mul_sum] at total
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast pos : (0:ℝ)<N)).mp
  nlinarith only [total,extra,logs]

theorem power_band_bound {p : ℕ} (hp : 2≤p) (e : ℕ) :
    ∑ q∈(p^e).primesLE.filter (fun q => p≤q), (q:ℝ)⁻¹ ≤ 2*e := by
  have pos : 0<p := by omega
  have lp : 0<log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  let S := (p^e).primesLE.filter (fun q => p≤q)
  have part := sum_le_sum (s:=S) (f:=fun q : ℕ => log (p:ℝ)*(q:ℝ)⁻¹) (g:=fun q : ℕ => log (q:ℝ)/q)
    (fun q h => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast pos)
        (by exact_mod_cast (mem_filter.mp h).2)) (by positivity))
  have full := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => log (q:ℝ)/q)
    (filter_subset (fun q => p≤q) (p^e).primesLE) (fun q h _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le)) (by positivity))
  have cap := harmonic_log_bound (pow_pos pos e)
  rw [Nat.cast_pow,Real.log_pow] at cap
  rw [←mul_sum] at part
  apply (mul_le_mul_iff_right₀ lp).mp
  change log (p:ℝ)*(∑ q∈S,(q:ℝ)⁻¹)≤_
  change (∑ q∈S, log (q:ℝ)/q)≤_ at full
  nlinarith only [part,full,cap]

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.log_factorial_factors
#print axioms Green51PrimeTupleSpectra.first_multiple
#print axioms Green51PrimeTupleSpectra.harmonic_log_bound
#print axioms Green51PrimeTupleSpectra.power_band_bound
