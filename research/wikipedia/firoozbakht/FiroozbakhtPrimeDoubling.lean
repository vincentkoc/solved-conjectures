import FormalConjectures.Wikipedia.Firoozbakht
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's estimates give a bounded logarithmic increment under index doubling. -/

open Filter Real
namespace Firoozbakht.GlobalInversions

noncomputable abbrev primeAt := Nat.nth Nat.Prime
noncomputable def weight (n : ℕ) : ℝ := log (primeAt n)

theorem weight_mono : Monotone weight := fun i j le =>
  log_le_log (by exact_mod_cast (Nat.prime_nth_prime i).pos)
    (Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone le))

theorem weight_grows : Tendsto weight atTop atTop := tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop)

theorem weight_pos (n : ℕ) : 0 < weight n := log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)

private theorem lower_budget : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ 4*N.primeCounting*log N := by
  have top : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
    eventually_ge_atTop (2:ℕ)] with N slow hN
  have n2 : (2:ℝ)≤N := by exact_mod_cast hN
  have h := (div_le_iff₀ (log_pos (by linarith : (1:ℝ)<N))).mp (Chebyshev.pi_ge N)
  have s : log ((N:ℝ)+1) ≤ 1/8*((N:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1≤(N:ℝ)+1)),
      abs_of_nonneg (by positivity : (0:ℝ)≤N+1)] using slow
  have half : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [s,h,n2,mul_le_mul_of_nonneg_right half (Nat.cast_nonneg (α:=ℝ) N)]

private theorem upper_budget : ∀ᶠ N : ℕ in atTop, (N.primeCounting:ℝ)*log N ≤ 3*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (2:ℕ)] with N up hn
  rw [Nat.floor_natCast] at up
  have pos : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have four : log 4 < 2 := by rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
                              linarith only [log_two_lt_d9]
  exact ((le_div_iff₀ pos).mp up).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem prime_doubling : ∀ᶠ n : ℕ in atTop, primeAt (2*n) ≤ 64*primeAt n := by
  have gp : Tendsto primeAt atTop atTop := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have g64 : Tendsto (fun n => 64*primeAt n) atTop atTop :=
    tendsto_atTop_mono (fun n => show primeAt n ≤ 64*primeAt n by omega) gp
  filter_upwards [gp.eventually upper_budget,g64.eventually lower_budget,gp.eventually_ge_atTop 64]
    with n up lo size
  let p := primeAt n
  change (p.primeCounting:ℝ)*log p ≤ 3*p at up
  change ((64*p:ℕ):ℝ) ≤ 4*(64*p).primeCounting*log ((64*p:ℕ):ℝ) at lo
  have count : p.primeCounting=n+1 := Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have pos : (0:ℝ)<p := by exact_mod_cast (Nat.prime_nth_prime n).pos
  have lg : log 64 ≤ log (p:ℝ) := log_le_log (by norm_num) (by exact_mod_cast size)
  push_cast at lo
  rw [log_mul (by norm_num) pos.ne'] at lo
  have cmp : 2*n < (64*p).primeCounting := by
    by_contra! small
    have sm : ((64*p).primeCounting:ℝ) ≤ 2*n := by exact_mod_cast small
    rw [count,Nat.cast_add,Nat.cast_one] at up
    have lpos := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Nat.prime_nth_prime n).one_le)
    nlinarith only [lo,up,pos,lpos,mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ)≤(64*p).primeCounting),
      mul_le_mul_of_nonneg_right sm lpos]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) cmp)

theorem increment_budget : ∀ᶠ i : ℕ in atTop, weight (2*i)-weight i ≤ log 64 := by
  filter_upwards [prime_doubling] with i h
  have pos : (0:ℝ)<primeAt i := by exact_mod_cast (Nat.prime_nth_prime i).pos
  have bound := log_le_log (by exact_mod_cast (Nat.prime_nth_prime (2*i)).pos)
    (show (primeAt (2*i):ℝ) ≤ 64*primeAt i by exact_mod_cast h)
  rw [log_mul (by norm_num) pos.ne'] at bound
  dsimp [weight]; linarith

#print axioms Firoozbakht.GlobalInversions.prime_doubling
#print axioms Firoozbakht.GlobalInversions.increment_budget
end Firoozbakht.GlobalInversions
