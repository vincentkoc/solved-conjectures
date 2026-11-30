import CunninghamJonesExceptionalPrimeWeight
import CunninghamJonesPrimeWeightTail

/-! Simultaneous Jones prime-power irreducibility in every sub-fifth-root window. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Real Filter
open scoped Classical Topology
noncomputable section

theorem fifth_root_estimate : ∀ᶠ X : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (X:ℝ)^(1/5:ℝ) →
    ((badBases T X).card:ℝ)/X.primeCounting ≤ (sqrt X+1)/X.primeCounting+
      32/((X:ℝ)^(1/5:ℝ))+2432*((T:ℝ)/(X:ℝ)^(1/5:ℝ))^(5/7:ℝ) := by
  filter_upwards [weight_counting,eventually_ge_atTop 1] with X weights hx
  let D := (X:ℝ)^(1/5:ℝ)
  have xr : (1:ℝ) ≤ X := by exact_mod_cast hx
  have xp := zero_lt_one.trans_le xr
  have d1 : 1 ≤ D := one_le_rpow xr (by norm_num)
  have dp := zero_lt_one.trans_le d1
  have d5 : D^5=(X:ℝ) := by
    dsimp [D];rw [←rpow_mul_natCast xp.le];norm_num
  intro T ht
  change (T:ℝ) ≤ D at ht
  have win : T^3 ≤ X^2 := by
    have real_win : (T:ℝ)^3 ≤ (X:ℝ)^2 := by
      calc
        _ ≤ D^3 := by gcongr
        _ ≤ D^(5*2) := pow_le_pow_right₀ d1 (by decide)
        _ = _ := by rw [pow_mul,d5]
    exact_mod_cast real_win
  have frac : 4*(4*(T:ℝ)*(T+1))/X ≤ 32/D := by
    rw [div_le_div_iff₀ xp dp,←d5]
    calc
      _ ≤ 4*(4*D*(2*D))*D := by gcongr;linarith
      _ = 32*D^3 := by ring
      _ ≤ 32*D^5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by decide : (3:ℕ)≤5)) (by norm_num)
  have pow_eq : (X:ℝ)^(6/7:ℝ)*D^(5/7:ℝ)=X := by
    dsimp [D]
    rw [←rpow_mul xp.le,←rpow_add xp]
    norm_num
  have balance : 4*(608*(X:ℝ)^(6/7:ℝ)*(T:ℝ)^(5/7:ℝ))/X =
      2432*((T:ℝ)/D)^(5/7:ℝ) := by
    rw [div_rpow (Nat.cast_nonneg T) dp.le]
    field_simp [ne_of_gt xp,ne_of_gt (rpow_pos_of_pos dp (5/7:ℝ))]
    nlinarith only [congrArg (fun z : ℝ => (T:ℝ)^(5/7:ℝ)*z) pow_eq]
  have cnt := weights (badBases T X)
  have wt := total_base_weight hx win
  have bound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left wt (by norm_num : (0:ℝ)≤4)) xp.le
  rw [mul_add,add_div,balance] at bound
  change _ ≤ _+32/D+2432*((T:ℝ)/D)^(5/7:ℝ)
  linarith only [cnt,bound,frac]

theorem fifth_root_windows {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/(X:ℝ)^(1/5:ℝ))
    atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((badBases (T X) X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have fall := tendsto_inv_atTop_zero.comp grow
  have power := (Real.continuous_rpow_const (by norm_num : (0:ℝ)≤5/7)).continuousAt.tendsto.comp width
  simp only [zero_rpow (by norm_num : (5/7:ℝ)≠0)] at power
  have upper := (Erdos478.MaximalWindows.small_prime_mass.add (fall.const_mul 32)).add (power.const_mul 2432)
  simp only [mul_zero,add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [fifth_root_estimate,width.eventually_lt_const (by norm_num : (0:ℝ)<1),
        eventually_ge_atTop 1] with X est sm one
    have xp : (0:ℝ) < X := by exact_mod_cast one
    have ht := (div_lt_iff₀ (rpow_pos_of_pos xp (1/5:ℝ))).mp sm
    simpa only [Function.comp_apply,one_mul,div_eq_mul_inv] using est (T X) (by linarith)

#print axioms fifth_root_estimate
#print axioms fifth_root_windows
end
end CunninghamChain.JonesOrderGrid
