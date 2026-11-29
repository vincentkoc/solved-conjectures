import CunninghamLongPrefixBinomial

/-! An explicit moving-length estimate from the base-two multiplicative orders. -/

namespace CunninghamChain.CyclicSieve

open Finset Filter Real

/-- Squarefree products of r primes have enough local variance to give a
power saving. Both the mass and the allowed product size are explicit. -/
theorem moving_order_bound :
    ∀ᶠ k : ℕ in atTop, ∀ (b : Bool) (r N : ℕ), 0 < r →
      let Z : ℕ := 16*k^2
      let W := (k:ℝ)*log 2/(32*r*log Z)
      1 ≤ W → (Z^r)^2 ≤ N+1 →
      ((primePrefixSeedCount b k N - (Z+1):ℕ):ℝ)*W^r ≤
        6*((N:ℝ)+1)*(1+log (N+1)) := by
  filter_upwards [SquarefreeDensity.plentiful_large_orders,eventually_ge_atTop 2] with k ex hk
  intro b r N hr Z W hw hN
  obtain ⟨Q,sub,orders,num⟩ := ex
  have zpos : 1<Z := by dsimp [Z]; nlinarith
  have zform : (Z:ℝ)=16*(k:ℝ)^2 := by simp [Z]
  rw [← zform] at num
  have lz : 0 < log (Z:ℝ) := log_pos (by exact_mod_cast zpos)
  have rpos : (0:ℝ)<r := by exact_mod_cast hr
  have kp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hwide : (32*(r:ℝ))*log Z ≤ k*log 2 := by
    have h := (le_div_iff₀ (by positivity : 0<32*(r:ℝ)*log Z)).mp hw
    simpa only [one_mul] using h
  have count : 2*r ≤ Q.card := by
    have lhs : (2*(r:ℝ))*log Z ≤ (k:ℝ)^2*log 2 := by
      have hscale : k*log 2 ≤ (k:ℝ)^2*log 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [show (2:ℝ)≤k by exact_mod_cast hk]) hlog.le
      nlinarith [mul_nonneg rpos.le lz.le]
    exact_mod_cast le_of_mul_le_mul_right (lhs.trans num) lz
  have comparison : W ≤ (Q.card/(2*(r:ℝ)))*((k:ℝ)/Z) := by
    dsimp only [W]
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [zform] at num ⊢
    nlinarith only [mul_le_mul_of_nonneg_left num (by positivity : 0≤32*(r:ℝ)*k)]
  have bw := binomial_mass hr count
  have amp : W^r ≤ (Q.card.choose r:ℝ)*((k:ℝ)/Z)^r := calc
    _ ≤ ((Q.card/(2*(r:ℝ)))*((k:ℝ)/Z))^r := pow_le_pow_left₀ (by linarith) comparison r
    _ = _ := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_right bw (by positivity)
  have H := prefix_binomial_bound b k r Z N Q (fun q hq => ⟨Nat.prime_of_mem_primesLE (sub hq),
    (orders q hq).1,(orders q hq).2,Nat.le_of_mem_primesLE (sub hq)⟩)
  let Y := (Z^r)^2
  have yge : 0 < Y := by dsimp [Y]; positivity
  have yr : (Y:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hN
  have hp : (harmonic Y:ℝ) ≤ 1+log ((N:ℝ)+1) := (harmonic_le_one_add_log Y).trans
    (add_le_add_right (log_le_log (by exact_mod_cast yge) yr) 1)
  have logn : 0 ≤ log ((N:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have last : (Y:ℝ)*(harmonic Y:ℝ) ≤ ((N:ℝ)+1)*(1+log ((N:ℝ)+1)) :=
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right yr (by linarith))
  refine ((mul_le_mul_of_nonneg_left amp (Nat.cast_nonneg _)).trans H).trans ?_
  change 2*((N+1:ℕ)+2*(Y:ℝ)*(harmonic Y:ℝ)) ≤ _
  push_cast
  nlinarith only [last,mul_nonneg (by positivity : 0≤(N:ℝ)+1) logn]

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.moving_order_bound
