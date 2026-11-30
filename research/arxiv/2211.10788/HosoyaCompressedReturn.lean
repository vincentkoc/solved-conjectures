import HosoyaRoughDyadicPeriods

/-! Return periods for arbitrary prime cutoffs on the upper Hosoya sequence. -/
namespace Arxiv.«2211.10788».RoughReturns
open Real

noncomputable def compressionConstant : ℝ := 64 * 2^64 * periodConstant

private theorem log_cutoff (h : ℕ) : log (cutoff h:ℝ) = (64*(h:ℝ))*log 2 := by
  simp only [cutoff,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]

private theorem compressed_at {y u h : ℕ} (y0 : 0<y) (hc : 2≤h)
    (hi : y<cutoff h) (cap : cutoff h ≤ 2^64*y) (twice : 2*h≤u) (lower : 2^u≤y) :
    ∃ M : ℕ, 0<M ∧ log M*log y ≤ compressionConstant*y*(1+log (log y)) ∧
      ∀ p≤y, p.Prime → Function.Periodic (fun n => lucasFibonacciSum n%p) M := by
  have upperlog : log y ≤ 64*(h:ℝ) := by
    have e := Real.log_le_log (Nat.cast_pos.mpr y0) (show (y:ℝ)≤cutoff h by exact_mod_cast hi.le)
    rw [log_cutoff] at e
    exact e.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) (Nat.cast_nonneg h))
      (by linarith only [Real.log_two_lt_d9]))
  have lowerlog : (h:ℝ) ≤ log y := by
    have e := Real.log_le_log (show (0:ℝ)<2^u by positivity) (show (2:ℝ)^u≤y by exact_mod_cast lower)
    rw [Real.log_pow] at e
    have t : 2*(h:ℝ)≤u := by exact_mod_cast twice
    nlinarith only [e,t,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2≤log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) u)]
  have logs := Real.log_le_log (show (0:ℝ)<h by exact_mod_cast (show 0<h by omega)) lowerlog
  have hp : 0 < periodConstant := by unfold periodConstant averageConstant;positivity
  have mpos := returnPeriod_pos h
  have ml : 0 ≤ log (returnPeriod h) := Real.log_nonneg (by exact_mod_cast mpos)
  refine ⟨returnPeriod h,mpos,?_,fun _ ple prim => returnPeriod_periodic hc (ple.trans_lt hi) prim⟩
  have r := returnPeriod_log hc
  calc
    log (returnPeriod h)*log y ≤ 64*((h:ℝ)*log (returnPeriod h)) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left upperlog ml
    _ ≤ 64*(periodConstant*(cutoff h:ℝ)*(1+log h)) := mul_le_mul_of_nonneg_left r (by norm_num)
    _ ≤ 64*(periodConstant*((2:ℝ)^64*y)*(1+log (log y))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast cap) hp.le) (add_le_add_right logs 1)
        (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (show 1≤h by omega)))) (by positivity)
    _ = _ := by unfold compressionConstant;ring

theorem compressed_period (y : ℕ) (hy : 2^128 ≤ y) :
    ∃ M : ℕ, 0<M ∧ log M*log y ≤ compressionConstant*y*(1+log (log y)) ∧
      ∀ p≤y, p.Prime → Function.Periodic (fun n => lucasFibonacciSum n%p) M := by
  let u := Nat.log 2 y
  let h := u/64+1
  have y0 : 0<y := by omega
  have ulo : 128 ≤ u := Nat.le_log_of_pow_le (by decide) hy
  have lower : 2^u ≤ y := Nat.pow_log_le_self _ y0.ne'
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) y
  have hc : 2≤h := by dsimp [h];omega
  have hi : y<cutoff h := upper.trans_le (Nat.pow_le_pow_right (by decide) (by
    change u+1≤64*(u/64+1);omega))
  have cap : cutoff h ≤ 2^64*y := by
    calc
      cutoff h ≤ 2^(64+u) := Nat.pow_le_pow_right (by decide) (by change 64*(u/64+1)≤64+u;omega)
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_left _ lower
  exact compressed_at y0 hc hi cap (by dsimp [h];omega) lower

theorem compressed_return (y : ℕ) (hy : 2^128 ≤ y) :
    ∃ M : ℕ, 0<M ∧ log M*log y ≤ compressionConstant*y*(1+log (log y)) ∧
      ∀ n, M∣n → ∀ p≤y, p.Prime → ¬p ∣ lucasFibonacciSum n := by
  obtain ⟨M,mp,bound,per⟩ := compressed_period y hy
  refine ⟨M,mp,bound,?_⟩
  intro n hn p le hp bad
  obtain ⟨k,hk⟩ := hn
  have atZero := (per p le hp).nat_mul k 0
  change lucasFibonacciSum (0+k*M) ≡ lucasFibonacciSum 0 [MOD p] at atZero
  rw [Nat.zero_add,Nat.mul_comm k,←hk,lucas_fibonacci_sum_zero] at atZero
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (atZero.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))

#print axioms compressed_period
#print axioms compressed_return
end Arxiv.«2211.10788».RoughReturns
