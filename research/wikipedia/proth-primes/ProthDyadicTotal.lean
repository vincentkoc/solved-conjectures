import ProthCumulativeCover

/-! # A cumulative upper bound at real and integer size cutoffs -/

open Finset Real
namespace ProthPrime.Counting

noncomputable def rowsBelow (t : ℕ) : ℝ := ∑ n ∈ range t, ((row n (2^n)).card:ℝ)

theorem partial_rows {t : ℕ} (ht : 32 ≤ t) :
    rowsBelow t*(t*log 2) ≤ 2048*(2:ℝ)^t := by
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  induction t, ht using Nat.le_induction with
  | base =>
    have hc : rowsBelow 32 ≤ 32*(2:ℝ)^32 := calc
      _ ≤ ∑ _n ∈ range 32, (2:ℝ)^32 := by
        apply sum_le_sum
        intro n hn
        have cc := card_filter_le (range (2^n)) (fun k : ℕ => k%2=1 ∧ (k*2^n+1).Prime)
        simp only [card_range] at cc
        exact_mod_cast cc.trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hn).le)
      _ = _ := by simp
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul hc (show (32:ℝ)*log 2 ≤ 32 by linarith) (by positivity) (by positivity)
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have hs : rowsBelow (n+1)=rowsBelow n+(row n (2^n)).card := sum_range_succ ..
    have h0 : 0 ≤ rowsBelow n + ((row n (2^n)).card:ℝ) := by unfold rowsBelow; positivity
    have hn' : 32 ≤ (n:ℝ) := by exact_mod_cast hn
    have hratio : (n+1:ℝ)*log 2 ≤ 3/2*(n*log 2) := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-2) hl]
    have hscale := mul_le_mul_of_nonneg_left hratio h0
    have hr := row_bound hn
    rw [hs,pow_succ,Nat.cast_succ]
    nlinarith only [hscale,ih,hr,show 0 ≤ (2:ℝ)^n by positivity]

theorem dyadic_total {t : ℕ} (ht : 32 ≤ t) :
    ((primeValues ((2^t)^2)).card:ℝ)*(t*log 2) ≤ 2432*(2:ℝ)^t := by
  have cover : ((primeValues ((2^t)^2)).card:ℝ) ≤ rowsBelow t+(candidates t 0 (2^t)).card := by
    unfold rowsBelow
    exact_mod_cast cumulative_cover t
  have h := mul_le_mul_of_nonneg_right cover (show 0 ≤ (t:ℝ)*log 2 by positivity)
  linarith only [h,partial_rows ht,dyadic_sieve ht le_rfl 0]

end ProthPrime.Counting

#print axioms ProthPrime.Counting.partial_rows
#print axioms ProthPrime.Counting.dyadic_total
