import LemoineDyadicPrimeSupply

/-! # The logarithmic lower bound for primes between n and 2n -/

open Filter Real
namespace Lemoine.RepresentationCounts

theorem dyadic_prime_supply : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) ≤ 8*(dyadicPrimes n).card*log (2*(n:ℝ)) := by
  have top : Tendsto (fun n : ℕ ↦ 2*(n:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_natCast_atTop_atTop
  have sub := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/64)
  filter_upwards [eventually_ge_atTop (4:ℕ),top.eventually sub] with n hn small
  let s := (2*n).sqrt
  let k := (dyadicPrimes n).card
  have nr : (4:ℝ)≤n := by exact_mod_cast hn
  have pos : 0<(n:ℝ) := by linarith
  have two : 0<2*(n:ℝ) := by linarith
  have logpos : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  have sq : (sqrt (2*(n:ℝ)))^2 = 2*n := sq_sqrt two.le
  have sl : (s:ℝ) ≤ sqrt (2*(n:ℝ)) := by
    simpa only [s,Nat.cast_mul,Nat.cast_ofNat] using (nat_sqrt_le_real_sqrt (a:=2*n))
  have sr : 2 ≤ sqrt (2*(n:ℝ)) := by nlinarith only [sq,nr,sqrt_nonneg (2*(n:ℝ))]
  change ‖log (2*(n:ℝ))‖ ≤ (1/64)*‖(2*(n:ℝ))^(1/2:ℝ)‖ at small
  rw [←sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg logpos,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _)] at small
  have err := mul_le_mul (by linarith : (s:ℝ)+2 ≤ 2*sqrt (2*(n:ℝ))) small logpos
    (by positivity)
  have natBound := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left n (binomial_dyadic_bound n (by omega)))
  have rb : (4:ℝ)^n ≤ (n:ℝ)*((2*(n:ℝ))^(s+1)*4^(2*n/3)*(2*(n:ℝ))^k) := by
    exact_mod_cast natBound
  have l := log_le_log (by positivity) rb
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at l
  simp only [log_pow,Nat.cast_add,Nat.cast_one] at l
  have div : ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ)/3 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_div_le (α:=ℝ) (m:=2*n) (n:=3))
  have l4 : 1 ≤ log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; push_cast
    linarith [log_two_gt_d9]
  have diff := mul_le_mul_of_nonneg_right div (by linarith : 0 ≤ log 4)
  have ln := log_le_log pos (by linarith : (n:ℝ)≤2*(n:ℝ))
  change (n:ℝ) ≤ 8*(k:ℝ)*log (2*(n:ℝ))
  nlinarith only [l,err,sq,diff,ln,mul_le_mul_of_nonneg_left l4 pos.le]

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.dyadic_prime_supply
