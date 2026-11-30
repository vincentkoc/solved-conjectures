import RowlandDistinctPrimeCount

/-! A two-logarithm lower bound for the distinct prime increments in a physical window. -/

open Finset Real

namespace RowlandSequence.IncrementWindows

theorem loglog_count (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    (A K : ℕ) (hA : 3 ≤ A) (hK : 2 ≤ K) :
    log (log K / log (2*(A : ℝ)+1)) / log 2 - 1 <
      ((((Ioc A K).image rowlandDiff).filter Nat.Prime).card : ℝ) := by
  let t := (((Ioc A K).image rowlandDiff).filter Nat.Prime).card
  have non : K < horizon A (t+1) := by
    by_contra! h
    have impossible : t+1 ≤ t := distinct_count oneOrPrime A hA _ _ h
    omega
  have posK : 1 < (K : ℝ) := by exact_mod_cast hK
  have hbase : 1 < 2*(A : ℝ)+1 := by
    have : (3 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have posB := log_pos hbase
  have logbound := Real.log_lt_log (by linarith : 0 < (K : ℝ))
    (show (K : ℝ) < (2*(A : ℝ)+1)^(2^(t+1) : ℕ) by exact_mod_cast non)
  rw [Real.log_pow] at logbound
  have hratio : log K / log (2*(A : ℝ)+1) < (2 : ℝ)^(t+1) := by
    apply (div_lt_iff₀ posB).mpr
    simpa using logbound
  have hl := Real.log_lt_log (div_pos (log_pos posK) posB) hratio
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  change _ < (t : ℝ)
  have h := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr hl
  linarith

#print axioms RowlandSequence.IncrementWindows.loglog_count

end RowlandSequence.IncrementWindows
