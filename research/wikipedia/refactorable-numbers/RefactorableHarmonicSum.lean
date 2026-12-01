import RefactorableFiniteEulerProduct
import SternMertensProduct

/-! Harmonic mean of the exponent-one prime-factor weight. -/
namespace RefactorableNumber.SquareRootCount
open Finset Real

theorem prime_reciprocal_sum {k : ℕ} (hk : 2 ≤ k) :
    ∑ p ∈ k.primesBelow,(p:ℝ)⁻¹ ≤ 4+log (1+log k) := by
  have logpos : 0 ≤ log k := log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have pos : 0 < 1+log (k:ℝ) := by linarith
  have prod := SternPrime.QuadraticSieve.prime_product_lower hk
  have compare : (∏ p ∈ k.primesBelow,(1-(p:ℝ)⁻¹)) ≤ exp (-(∑ p ∈ k.primesBelow,(p:ℝ)⁻¹)) := by
    rw [← sum_neg_distrib,Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      have pp : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ pp)
    · intro p _
      linarith only [Real.add_one_le_exp (-(p:ℝ)⁻¹)]
  have eq : exp (-(4+log (1+log k))) = exp (-4)/(1+log k) := by
    rw [neg_add_rev,exp_add,exp_neg,exp_log pos]
    ring
  have both := prod.trans compare
  rw [← eq,exp_le_exp] at both
  linarith

theorem factorial_prime_set (N : ℕ) : N.factorial.primeFactors=(N+1).primesBelow := by
  ext p
  simp only [Nat.mem_primeFactors,Nat.mem_primesBelow,Nat.lt_succ_iff]
  exact ⟨fun ⟨hp,h⟩ => ⟨hp.dvd_factorial.mp h.1,hp⟩,fun ⟨h,hp⟩ => ⟨hp,hp.dvd_factorial.mpr h,Nat.factorial_ne_zero _⟩⟩

theorem harmonic_sum_bound {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1) {N : ℕ} (big : 1 ≤ N) :
    (∑ n ∈ Ioc 0 N,factorWeight z n / n) ≤
      exp (4*z+2*∑' n : ℕ,((n:ℝ)^2)⁻¹) * (1+log (N+1 : ℕ))^z := by
  let S := (N+1).primesBelow
  have h := harmonic_euler_bound hz small N
  rw [factorial_prime_set] at h
  have major : (∏ p ∈ S,(1+z/p+2/(p:ℝ)^2)) ≤
      exp (∑ p ∈ S,(z*(p:ℝ)⁻¹+2*((p:ℝ)^2)⁻¹)) := by
    rw [Real.exp_sum]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p _
    calc
      (1+z/p+2/(p:ℝ)^2) = (z*(p:ℝ)⁻¹+2*((p:ℝ)^2)⁻¹)+1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  have invs : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have s2 := invs.sum_le_tsum S (fun _ _ => by positivity)
  have s1 := prime_reciprocal_sum (k:=N+1) (by omega)
  have pos : 0 < 1+log ((N+1:ℕ):ℝ) := by
    have := log_nonneg (x:=((N+1:ℕ):ℝ)) (by exact_mod_cast (by omega : 1 ≤ N+1))
    linarith
  apply (h.trans major).trans
  rw [rpow_def_of_pos pos,← exp_add,exp_le_exp,sum_add_distrib,← mul_sum,← mul_sum]
  change (∑ p ∈ S,_) ≤ _ at s1
  linarith only [mul_le_mul_of_nonneg_left s1 hz,s2]

#print axioms RefactorableNumber.SquareRootCount.prime_reciprocal_sum
#print axioms RefactorableNumber.SquareRootCount.harmonic_sum_bound

end RefactorableNumber.SquareRootCount
