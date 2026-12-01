import Mathlib

/-! # Overlap of divisor sets for consecutive factorial powers -/

namespace Green22DivisorOverlap

theorem power_card {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (((N ^ j).divisors.card : ℕ) : ℝ) = ∏ p ∈ N.primeFactors, ((j : ℝ) * N.factorization p + 1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.card_divisors (pow_ne_zero _ hN.ne'), Nat.primeFactors_pow_succ]
    simp [Nat.factorization_pow]

theorem inner_fraction {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (1 - (N.primeFactors.card : ℝ) / (j + 1)) * ((N ^ (j+1)).divisors.card : ℝ) ≤
      ((N ^ j).divisors.card : ℝ) := by
  let q : ℝ := j / (j+1)
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hj.le
  have hq' : q = 1 - 1 / (j + 1) := by dsimp [q]; field_simp; ring
  have hmin : -2 ≤ -(1 / ((j : ℝ)+1)) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (show 1 ≤ (j:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have hpow : 1 - (N.primeFactors.card : ℝ) / (j+1) ≤ q ^ N.primeFactors.card := by
    rw [hq']
    simpa only [sub_eq_add_neg, div_eq_mul_inv, mul_neg, one_mul] using one_add_mul_le_pow hmin N.primeFactors.card
  apply (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans
  rw [power_card hN, power_card hN]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    dsimp [q]
    rw [div_mul_eq_mul_div, div_le_iff₀ hj]
    nlinarith

def scale (y : ℕ) (hy : 0 < y) : ℕ ↪ ℕ := ⟨(y * ·), fun _ _ => Nat.eq_of_mul_eq_mul_left hy⟩

theorem scale_inner_subset {N y : ℕ} (hN : 0 < N) (hy : 0 < y) (hyd : y ∣ N) (j : ℕ) :
    ((N ^ j).divisors.map (scale y hy)) ⊆ (N ^ (j+1)).divisors := by
  intro n hn
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hn
  apply Nat.mem_divisors.2
  exact ⟨by change y * a ∣ N ^ (j+1); simpa [pow_succ, mul_comm N] using Nat.mul_dvd_mul hyd (Nat.dvd_of_mem_divisors ha),
    pow_ne_zero _ hN.ne'⟩

theorem prime_count_factorial (M : ℕ) : M.factorial.primeFactors.card ≤ M := by
  apply (Finset.card_le_card (t := Finset.Icc 1 M) ?_).trans
  · simp
  · intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_Icc.2 ⟨h.pos, h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩

theorem factorial_boundary (M j : ℕ) :
    (((M.factorial ^ (j+1)).divisors.card : ℝ) - ((M.factorial ^ j).divisors.card : ℝ)) ≤
      M / ((j:ℝ)+1) * ((M.factorial ^ (j+1)).divisors.card : ℝ) := by
  have h := inner_fraction (Nat.factorial_pos M) j
  have hh : (M.factorial.primeFactors.card : ℝ) ≤ M := by exact_mod_cast prime_count_factorial M
  have h' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ j+1))
    (Nat.cast_nonneg (M.factorial ^ (j+1)).divisors.card : (0:ℝ) ≤ _)
  linarith

#print axioms factorial_boundary
#print axioms scale_inner_subset
end Green22DivisorOverlap
