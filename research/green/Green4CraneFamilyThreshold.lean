import Mathlib

/-! # The sign of the adjacent-rank difference. -/

namespace Green4CraneFamilyThreshold

/-- Cross-multiplied change in the permutation count from size k to size k+1. -/
def difference (n k : ℤ) : ℤ :=
  (k+1)*(n-2*k)*(n-2*k-1) - k*(n-k)*(n-k-1)

theorem negative_of_below {n k : ℤ} (hk : 1 ≤ k) (hn : 2*k+2 ≤ n)
    (h : 2*n ≤ 4*k^2+5*k) : difference n k < 0 := by
  have hz := mul_nonpos_of_nonpos_of_nonneg
    (show 2*n-(4*k^2+5*k) ≤ 0 by omega) (show 0 ≤ 2*n-3*k-2 by omega)
  unfold difference
  nlinarith [sq_nonneg k]

theorem positive_of_above {n k : ℤ} (hk : 1 ≤ k) (hn : 6 ≤ n)
    (h : 4*k^2+5*k < 2*n) : 0 < difference n k := by
  by_cases h1 : k = 1
  · subst k
    unfold difference
    nlinarith [mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ n-2 by omega)]
  · have hd : 0 ≤ 2*n-(4*k^2+5*k+1) := by omega
    have ht : 0 ≤ 4*k^2+2*k+(2*n-(4*k^2+5*k+1)) := by nlinarith [sq_nonneg k]
    have hp := mul_nonneg hd ht
    have hk2 : 2 ≤ k := by omega
    unfold difference
    nlinarith [mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ k+2 by omega)]

theorem step_pos_iff {n k : ℤ} (hn : 6 ≤ n) (hk : 1 ≤ k) (hb : 2*k+2 ≤ n) :
    0 < difference n k ↔ 4*k^2+5*k < 2*n := by
  constructor
  · intro hd
    by_contra! he
    exact (not_lt_of_ge (le_of_lt hd)) (negative_of_below hk hb he)
  · exact positive_of_above hk hn

end Green4CraneFamilyThreshold

#print axioms Green4CraneFamilyThreshold.difference
#print axioms Green4CraneFamilyThreshold.negative_of_below
#print axioms Green4CraneFamilyThreshold.positive_of_above
#print axioms Green4CraneFamilyThreshold.step_pos_iff
