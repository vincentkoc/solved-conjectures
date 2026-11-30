import BunyakovskySieveBudget

/-! # Polynomial sieving levels at every sufficiently large cutoff -/

open CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

/-- Above the explicit threshold one can use a level exceeding every one of
the fixed coefficients and still pay for the sieve on an interval of length N. -/
theorem level_at_cutoff {H A M N : ℕ} (hH : 1 < H) (hA : 0 < A)
    (hn : (level H M)^A ≤ N) :
    ∃ J, M ≤ level H J ∧ (level H J)^A ≤ N ∧ N < (level H J)^(2*A) := by
  classical
  let P (j : ℕ) := (level H j)^A ≤ N
  have grow (j : ℕ) : j < level H j :=
    (Nat.lt_two_pow_self (n:=j)).trans_le
      ((Nat.lt_two_pow_self (n:=2^j)).le.trans (Nat.pow_le_pow_left hH _))
  have mn : M ≤ N := ((grow M).le.trans (Nat.le_self_pow hA.ne' _)).trans hn
  let J := Nat.findGreatest P N
  have yes : P J := Nat.findGreatest_spec (P:=P) mn hn
  have mj : M ≤ J := Nat.le_findGreatest (P:=P) mn hn
  have next : ¬ P (J+1) := by
    by_cases h : J+1 ≤ N
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
    · exact fun he => h (((grow (J+1)).le.trans (Nat.le_self_pow hA.ne' _)).trans he)
  change ¬(level H (J+1))^A ≤ N at next
  have sq : level H (J+1) = (level H J)^2 := by simp [level,Nat.pow_succ,←pow_mul]
  rw [sq,←pow_mul,not_le] at next
  exact ⟨J,mj.trans (grow J).le,yes,next⟩

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.level_at_cutoff
