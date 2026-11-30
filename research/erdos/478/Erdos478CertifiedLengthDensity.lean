import Erdos478PrimeBandWeights

/-! At full Mangoldt density the selected ordinary prime fraction tends
to one. Chebyshev's integral identity supplies its denominator. -/
namespace Erdos478.PrimeLengthSieve
open Finset Filter BandWeights
open scoped Topology Classical
noncomputable section

theorem selected_prime_log_sum (P : ℕ → Prop) (N : ℕ) :
    primeWeight P N=∑ p∈N.primesLE.filter P,Real.log p := by
  rw [Nat.primesLE_eq_filter_Ioc_zero,filter_filter,sum_filter,primeWeight]
  apply sum_congr rfl
  intro n _
  by_cases p : P n <;> by_cases h : n.Prime <;> simp [p,h]

theorem full_prime_count_scale (h : countingInput (fun _ => True) 1) :
    Tendsto (fun N : ℕ => (N.primeCounting:ℝ)*Real.log N/N) atTop (𝓝 1) := by
  have weight := prime_weight_limit h
  have theta : Tendsto (fun N : ℕ => Chebyshev.theta N/N) atTop (𝓝 1) := by
    apply weight.congr' (Eventually.of_forall fun N => ?_)
    change primeWeight (fun _ => True) N/N=Chebyshev.theta N/N
    rw [selected_prime_log_sum,Chebyshev.theta_eq_sum_primesLE_log]
    simp only [sum_filter,if_true]
  have integral := (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact fun e => (div_ne_zero (by linarith) (Real.log_pos hx).ne' e).elim)).mp
    Chebyshev.integral_theta_div_log_sq_isLittleO
  have err := integral.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have total := theta.add err
  rw [add_zero] at total
  apply total.congr'
  filter_upwards [eventually_ge_atTop 2] with N big
  have hx : (2:ℝ)≤N := by exact_mod_cast big
  have nz : (N:ℝ)≠0 := by linarith
  have lognz := (Real.log_pos (show (1:ℝ)<N by linarith)).ne'
  have eq := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  rw [Nat.floor_natCast] at eq
  dsimp only [Function.comp_apply,Pi.add_apply]
  rw [eq]
  field_simp

theorem full_weight_prime_fraction {P : ℕ → Prop}
    (all : countingInput (fun _ => True) 1) (good : countingInput P 1) :
    Tendsto (fun N : ℕ => ((N.primesLE.filter P).card:ℝ)/N.primeCounting) atTop (𝓝 1) := by
  have low := (prime_weight_limit good).div (full_prime_count_scale all) one_ne_zero
  rw [div_one] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with N big pc
    have lp : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have np : 0<(N:ℝ) := by positivity
    have pp : 0<(N.primeCounting:ℝ) := by exact_mod_cast pc
    have bound : primeWeight P N≤(N.primesLE.filter P).card*Real.log N := by
      rw [selected_prime_log_sum]
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=N.primesLE.filter P) (g:=fun _ => Real.log (N:ℝ)) (fun p hp =>
          Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos)
            (by exact_mod_cast Nat.le_of_mem_primesLE (mem_filter.mp hp).1)))
    change (primeWeight P N/N)/((N.primeCounting:ℝ)*Real.log N/N)≤_
    rw [div_div_div_cancel_right₀ np.ne',div_le_div_iff₀ (mul_pos pp lp) pp]
    calc
      _ ≤ ((N.primesLE.filter P).card*Real.log N)*N.primeCounting := mul_le_mul_of_nonneg_right bound pp.le
      _ = _ := by ring
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with N pc
    apply (div_le_one (by exact_mod_cast pc : 0<(N.primeCounting:ℝ))).mpr
    exact_mod_cast (card_filter_le N.primesLE P).trans_eq (Nat.primesLE_card_eq_primeCounting N)

#print axioms selected_prime_log_sum
#print axioms full_prime_count_scale
#print axioms full_weight_prime_fraction
end
end Erdos478.PrimeLengthSieve
