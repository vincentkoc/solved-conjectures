import LemoineRepresentationCounts

/-! # A uniform mean bound for products over the prime divisors of an integer -/

open Finset
namespace Lemoine.RepresentationCounts

private theorem subsets_of_divisors {n Y : ℕ} (positive : 0<n) (le : n≤Y) :
    (Y.primesLE.powerset.filter fun t ↦ (∏ p ∈ t,p) ∣ n) = n.primeFactors.powerset := by
  ext t
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨s,dv⟩ p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (s hp),
      (dvd_prod_of_mem id hp).trans dv,positive.ne'⟩
  · intro s
    exact ⟨fun p hp ↦ Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors (s hp)).trans le,
      Nat.prime_of_mem_primeFactors (s hp)⟩,
      (Finset.prod_dvd_prod_of_subset _ _ id s).trans n.prod_primeFactors_dvd⟩

/-- Joint divisibility by distinct primes occurs exactly floor(Y/product)
times in (0,Y]. Only the floor is dropped in this upper estimate. -/
theorem prime_divisor_mean (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (Y : ℕ) :
    ∑ n ∈ Ioc 0 Y, (∏ p ∈ n.primeFactors, (1+a p)) ≤
      Y*(∏ p ∈ Y.primesLE, (1+a p/(p:ℝ))) := by
  classical
  let w (t : Finset ℕ) := ∏ p ∈ t,a p
  let d (t : Finset ℕ) := ∏ p ∈ t,p
  have point (n : ℕ) (hn : n ∈ Ioc 0 Y) : (∏ p ∈ n.primeFactors, (1+a p)) =
      ∑ t ∈ Y.primesLE.powerset, if d t ∣ n then w t else 0 := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    rw [prod_one_add,← sum_filter]
    dsimp only [d,w]
    rw [subsets_of_divisors lo hi]
  calc
    _ = ∑ n ∈ Ioc 0 Y, ∑ t ∈ Y.primesLE.powerset, if d t ∣ n then w t else 0 :=
      sum_congr rfl point
    _ = ∑ t ∈ Y.primesLE.powerset, ∑ n ∈ Ioc 0 Y, if d t ∣ n then w t else 0 := sum_comm
    _ ≤ ∑ t ∈ Y.primesLE.powerset, (Y:ℝ)*(∏ p ∈ t, a p/(p:ℝ)) := by
      apply sum_le_sum
      intro t _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
      have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=Y) (n:=d t))
        (prod_nonneg (fun p _ ↦ ha p) : 0 ≤ w t)
      apply h.trans_eq
      dsimp only [d,w]
      rw [Nat.cast_prod,prod_div_distrib]
      ring
    _ = _ := by rw [prod_one_add,mul_sum]

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.prime_divisor_mean
