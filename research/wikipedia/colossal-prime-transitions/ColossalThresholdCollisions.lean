import ColossalIsolatedPrimeRatio

/-! Explicit restrictions on the prime powers which can share a first threshold. -/

set_option pp.fullNames true

open Real Finset
open scoped ArithmeticFunction.sigma

namespace ColossallyAbundantNumber.PrimeTransitions

theorem first_injective {p r : ℕ} (hp : 1<p) (hr : 1<r) (h : first p=first r) : p=r := by
  rcases lt_trichotomy p r with l|e|g
  · exact ((first_decreases hp l).ne h.symm).elim
  · exact e
  · exact ((first_decreases hr g).ne h).elim

theorem first_of_tie {p q r j : ℕ} (hp : 1<p) (hr : 1<r) (hq : 1<q)
    (u : (q:ℝ)^first p=marginal q j) (v : (q:ℝ)^first r=marginal q j) : p=r := by
  have qr : 1<(q:ℝ) := by exact_mod_cast hq
  exact first_injective hp hr ((Real.rpow_right_inj (by linarith) qr.ne').mp (u.trans v.symm))

theorem tie_index_pos {p q j : ℕ} (hp : 1<p) (hq : 1<q) (ne : q≠p)
    (h : (q:ℝ)^first p=marginal q j) : 0 < j := by
  by_contra! h₀
  obtain rfl : j=0 := by omega
  exact ne (first_of_tie hq hp hq (prime_first_eq hq) h)

/-- The logarithmic restriction retains the saving from the level of a prime power. -/
theorem tie_log_bound {p q j : ℕ} (hp : 1<p) (hq : q.Prime)
    (h : (q:ℝ)^first p=marginal q j) :
    (q:ℝ)^(j+1)*log q ≤ ((p:ℝ)+1)*log p := by
  have pr : 1<(p:ℝ) := by exact_mod_cast hp
  have qr : 1<(q:ℝ) := by exact_mod_cast hq.one_lt
  have lp := log_pos pr
  have lq := log_pos qr
  have pp : 0<(p:ℝ) := by linarith
  have qp : 0<(q:ℝ) := by linarith
  have sig : (q:ℝ)^j ≤ (σ 1 (q^j):ℝ) := by
    exact_mod_cast (show q^j ≤ σ 1 (q^j) by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
      exact single_le_sum_of_canonicallyOrdered (f:=fun i => q^i) (mem_range.mpr (by omega : j<j+1)))
  have den : (q:ℝ)^(j+1) ≤ q*(σ 1 (q^j):ℝ) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left sig qp.le
  have lo := one_sub_inv_le_log_of_pos (by positivity : 0 < 1+1/(p:ℝ))
  have lo' : 1/((p:ℝ)+1) ≤ log (1+1/(p:ℝ)) := by
    convert lo using 1
    field_simp
    ring
  have upper := log_le_sub_one_of_pos (by positivity : 0 < 1+1/((q:ℝ)*(σ 1 (q^j):ℝ)))
  have id := congrArg log h
  rw [log_rpow qp] at id
  have hi : first p*log q ≤ 1/(q:ℝ)^(j+1) := by
    rw [id,marginal]
    apply le_trans _ (one_div_le_one_div_of_le (by positivity) den)
    linarith only [upper]
  have left : 1 ≤ ((p:ℝ)+1)*(first p*log p) := by
    rw [first,div_mul_cancel₀ _ lp.ne']
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0<(p:ℝ)+1)).mp lo'
  have right := (le_div_iff₀ (by positivity : 0 < (q:ℝ)^(j+1))).mp hi
  calc
    _ ≤ (((p:ℝ)+1)*(first p*log p))*((q:ℝ)^(j+1)*log q) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right left (by positivity : 0 ≤ (q:ℝ)^(j+1)*log q)
    _ = (((p:ℝ)+1)*log p)*((first p*log q)*(q:ℝ)^(j+1)) := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left right (by positivity : 0 ≤ ((p:ℝ)+1)*log p)

/-- An integral bound uniform in the two primes and in the exponent. -/
theorem tie_power_bound {p q j : ℕ} (hp : 1<p) (hq : q.Prime)
    (h : (q:ℝ)^first p=marginal q j) : q^(j+1) ≤ (j+1)*(p+1) := by
  by_cases small : q^(j+1) ≤ p
  · exact small.trans (by nlinarith only [Nat.le_add_left 1 j])
  have pr : 0<(p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have qr : 1<(q:ℝ) := by exact_mod_cast hq.one_lt
  have lt : (p:ℝ) < (q:ℝ)^(j+1) := by exact_mod_cast (lt_of_not_ge small)
  have lp := log_lt_log pr lt
  rw [log_pow] at lp
  have h₀ := tie_log_bound hp hq h
  have cmp := h₀.trans (mul_le_mul_of_nonneg_left lp.le (by positivity))
  have res : (q:ℝ)^(j+1) ≤ ((j+1:ℕ):ℝ)*((p:ℝ)+1) := by
    apply le_of_mul_le_mul_right _ (log_pos qr)
    linarith only [cmp]
  exact_mod_cast res

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.tie_power_bound
