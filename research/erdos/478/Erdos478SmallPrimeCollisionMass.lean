import Erdos478CoarseCollisionBudget

/-! The discarded small primes have vanishing mass even for uncapped collision energy. -/
namespace Erdos478.MaximalWindows
open Real Filter Topology
noncomputable section

theorem quarter_prime_mass :
    Tendsto (fun X : ℕ => sqrt (sqrt (X:ℝ))*((sqrt (X:ℝ)+1)/X.primeCounting)) atTop (𝓝 0) := by
  have dec : Tendsto (fun X : ℕ => log X/sqrt (sqrt (X:ℝ))) atTop (𝓝 0) := by
    have old := (isLittleO_log_rpow_atTop (by norm_num : 0<(1/4:ℝ))).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply old.congr'
    filter_upwards with X
    dsimp only [Function.comp_def]
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have up := (dec.const_mul 2).div_const (log 2/2)
  simp only [mul_zero,zero_div] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [chebyshev_denominator,eventually_ge_atTop 2] with X pr hx
    let u := sqrt (sqrt (X:ℝ))
    let c := log 2/2
    have x : (1:ℝ)<X := by exact_mod_cast hx
    have sx := sqrt_pos.mpr (by linarith : (0:ℝ)<X)
    have cp : 0<c := by dsimp only [c];positivity
    have upos : 0<u := sqrt_pos.mpr sx
    change c*(X:ℝ)≤X.primeCounting*log X at pr
    have pp := pos_of_mul_pos_left ((mul_pos cp (by linarith : (0:ℝ)<X)).trans_le pr) (log_pos x).le
    have one : 1≤sqrt (X:ℝ) := one_le_sqrt.mpr x.le
    have e : u^2=sqrt (X:ℝ) := sq_sqrt sx.le
    have s : (sqrt (X:ℝ))^2=X := sq_sqrt (Nat.cast_nonneg _)
    change u*((sqrt (X:ℝ)+1)/X.primeCounting)≤(2*(log X/u))/c
    rw [←mul_div_assoc,←mul_div_assoc,div_div,div_le_div_iff₀ pp (mul_pos upos cp)]
    have y := mul_le_mul_of_nonneg_right (show sqrt (X:ℝ)+1≤2*sqrt X by linarith)
      (show 0≤c*u^2 by positivity)
    calc u*(sqrt (X:ℝ)+1)*(u*c) ≤ 2*c*(sqrt (X:ℝ)*u^2) := by linarith only [y]
         _ = 2*(c*X) := by rw [e,←sq,s];ring
         _ ≤ _ := by linarith only [pr]

theorem small_energy_cost (C : ℝ) :
    Tendsto (fun X : ℕ => (C+sqrt (sqrt (X:ℝ)))*((sqrt (X:ℝ)+1)/X.primeCounting)) atTop (𝓝 0) := by
  simpa only [add_mul,mul_zero,add_zero] using (small_prime_mass.const_mul C).add quarter_prime_mass

#print axioms quarter_prime_mass
#print axioms small_energy_cost
end
end Erdos478.MaximalWindows