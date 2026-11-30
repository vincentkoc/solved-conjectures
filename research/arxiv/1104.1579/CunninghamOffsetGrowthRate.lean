import CunninghamOffsetLogBounds

/-! The logarithm of the least admissible center has the same linear main term as the primitive-prime weight. -/
namespace CunninghamChain.ShiftedDivisor
open Real Filter
open scoped Topology
noncomputable section

theorem width_estimate {k : ℕ} (hk : 1≤k) : (bandWidth k:ℝ)≤3*(k:ℝ)^(3/4:ℝ) := by
  let s := ((2*k)^3).sqrt.sqrt
  have s4 : s^4≤(2*k)^3 := by
    have a := Nat.sqrt_le' (((2*k)^3).sqrt)
    have b := Nat.sqrt_le' ((2*k)^3)
    change s^2≤_ at a
    simpa only [←pow_mul] using (Nat.pow_le_pow_left a 2).trans b
  have non : (0:ℝ)≤k := Nat.cast_nonneg _
  have power : ((k:ℝ)^(3/4:ℝ))^4=(k:ℝ)^3 := by
    rw [←rpow_mul_natCast non]
    norm_num
  have bound : (s:ℝ)≤2*(k:ℝ)^(3/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [mul_pow,power]
    have a : (s:ℝ)^4≤(2*(k:ℝ))^3 := by exact_mod_cast s4
    nlinarith only [a,pow_nonneg non 3]
  have ge := one_le_rpow (by exact_mod_cast hk : (1:ℝ)≤k) (by norm_num : (0:ℝ)≤3/4)
  change ((s+1:ℕ):ℝ)≤_
  push_cast
  linarith

theorem offset_growth_error :
    Tendsto (fun k : ℕ => (log (leastOffset k+2:ℕ)-log (centerProduct k))/(k:ℝ)) atTop (𝓝 0) := by
  have toReal : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logSmall := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero).comp toReal
  have powLarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp toReal
  have cSmall : Tendsto (fun k : ℕ => log 7/(k:ℝ)^(1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop powLarge
  have major : Tendsto (fun k : ℕ => 6*(log 7/(k:ℝ)^(1/4:ℝ)+log k/(k:ℝ)^(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (cSmall.add logSmall).const_mul 6
  apply squeeze_zero' _ _ major
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact div_nonneg (log_offset_band hk).1 (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have one : (1:ℝ)≤k := by exact_mod_cast hk
    have pos : (0:ℝ)<k := by linarith
    have width := width_estimate hk
    have small : (k:ℝ)^(3/4:ℝ)≤k := by
      simpa using rpow_le_rpow_of_exponent_le one (by norm_num : (3/4:ℝ)≤1)
    have endpos : 0<bandEnd k := by unfold bandEnd;omega
    have bound : (bandEnd k:ℝ)≤7*k := by
      simp only [bandEnd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linarith
    have logb := log_le_log (by exact_mod_cast endpos : (0:ℝ)<bandEnd k) bound
    rw [log_mul (by norm_num) pos.ne'] at logb
    have non : 0≤log (bandEnd k) := log_nonneg (by exact_mod_cast endpos)
    have hi := (log_offset_band hk).2
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hi
    have top := hi.trans (mul_le_mul (show 2*(bandWidth k:ℝ)≤6*(k:ℝ)^(3/4:ℝ) by linarith) logb non (by positivity))
    have identity : (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(1/4:ℝ)=k := by
      rw [←rpow_add pos];norm_num
    apply (div_le_iff₀ pos).mpr
    apply top.trans
    have ne := (rpow_pos_of_pos pos (1/4:ℝ)).ne'
    field_simp
    nlinarith only [identity,congrArg (fun x : ℝ => 6*(log 7+log k)*x) identity]

theorem offset_growth_of_weight {δ : ℝ} (w : Tendsto (fun k : ℕ => conductorWeight k/k) atTop (𝓝 δ)) :
    Tendsto (fun k : ℕ => log (leastOffset k+2:ℕ)/(k:ℝ)) atTop (𝓝 δ) := by
  have c : Tendsto (fun k : ℕ => log 2/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := offset_growth_error.add (c.add w)
  simp only [zero_add] at lim
  apply lim.congr
  intro k
  rw [center_log]
  ring

#print axioms offset_growth_error
#print axioms offset_growth_of_weight
end
end CunninghamChain.ShiftedDivisor
