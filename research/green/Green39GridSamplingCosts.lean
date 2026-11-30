import Green39ThreeSetScales
import Green39SelectionPowerCosts

/-! # The two thinning costs for a cube-root grid -/

open Real Green39ThreeSetScales

namespace Green39GridSamplingCosts

theorem tests {N k : ℕ} {t : ℝ} (large : 1000000≤t) (power : t^96=k)
    (order : (N:ℝ)≤t^384) :
    probes t ≤ k ∧ 192 ≤ probes t ∧
    (((N^3:ℕ):ℝ)*(halfLevel t+halfLevel t).choose 192*
      (((probes t:ℕ):ℝ)/k)^192<1) ∧
    (((N^2:ℕ):ℝ)*(probes t*(halfLevel t+halfLevel t)).choose 192*
      (((probes t:ℕ):ℝ)/k)^192<1) := by
  have one : 1≤t := by linarith
  have tp : 0<t := zero_lt_one.trans_le one
  have kp : (0:ℝ)<k := power ▸ pow_pos tp _
  have s := rounded one 32
  have m := rounded one 24
  change t^32 ≤ (probes t:ℝ) ∧ (probes t:ℝ) ≤ 2*t^32 at s
  change t^24 ≤ (halfLevel t:ℝ) ∧ (halfLevel t:ℝ) ≤ 2*t^24 at m
  let M := halfLevel t+halfLevel t
  have ms : (M:ℝ)≤4*t^24 := by dsimp [M];push_cast;linarith only [m.2]
  have sn : 1≤(probes t:ℝ) := (one_le_pow₀ one).trans s.1
  have denom : 0<t^7 := pow_pos tp _
  have ratio : (probes t*M:ℕ)*((probes t:ℝ)/k) ≤ 1/t^7 := by
    push_cast
    rw [←mul_div_assoc,div_le_div_iff₀ kp denom,one_mul,←power]
    calc
      _ ≤ ((2*t^32)*(4*t^24)*(2*t^32))*t^7 := by gcongr <;> exact s.2
      _ = 16*t^95 := by ring
      _ ≤ _ := absorb one (by linarith) (by decide)
  have domin (m : ℕ) (bound : (m:ℝ)*((probes t:ℝ)/k)≤1/t^7) :
      ((N^3:ℕ):ℝ)*m.choose 192*((probes t:ℝ)/k)^192<1 := by
    have cast : (m.choose 192:ℝ) ≤ (m:ℝ)^192 := by exact_mod_cast Nat.choose_le_pow m 192
    calc
      _ ≤ (t^384)^3*((m:ℝ)*((probes t:ℝ)/k))^192 := by
        rw [mul_pow,←mul_assoc,Nat.cast_pow]
        gcongr
      _ ≤ (t^384)^3*(1/t^7)^192 := by gcongr
      _ < 1 := by
        rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_lt_one (by positivity),←pow_mul,←pow_mul]
        exact pow_lt_pow_right₀ (by linarith) (by decide)
  have nn : (N:ℝ)^2≤(N:ℝ)^3 := by
    by_cases zero : N=0
    · simp [zero]
    · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero) (by decide)
  refine ⟨?_,?_,domin M ?_,lt_of_le_of_lt ?_ (domin (probes t*M) ratio)⟩
  · exact_mod_cast (s.2.trans ((absorb one (by linarith : (2:ℝ)≤t) (by decide : 32<96)).trans power.le))
  · have big : (192:ℝ) ≤ t^32 := by
      apply le_trans (by linarith : (192:ℝ)≤t)
      simpa using pow_le_pow_right₀ one (by decide : 1≤32)
    exact_mod_cast big.trans s.1
  · apply le_trans _ ratio
    push_cast
    gcongr
    simpa using mul_le_mul_of_nonneg_right sn (show 0≤(M:ℝ) by positivity)
  · push_cast
    gcongr

#print axioms tests

end Green39GridSamplingCosts
