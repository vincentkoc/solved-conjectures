import Erdos478MaximalPrimeMean

/-! A continuous box width and the exact five-power calibration at a prime cutoff. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology
noncomputable section

theorem calibrate_collision_budget {X B : ℕ} (large : 2≤X) (bp : 0<B) {T c : ℝ} (tp : 1≤T) (cp : 0<c)
    (primeLower : c*X≤X.primeCounting*log X) (width : T^5*log (2*(B:ℝ)+1)≤X)
    (f : ℕ→ℝ) {L₀ : ℝ} (nn : 0≤L₀)
    (lowCap : ∀ p∈Nat.primesLE X,(p:ℝ)<sqrt X → f p≤L₀)
    (highCap : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p →
      f p≤2/((⌊T⌋₊:ℕ):ℝ)+B/((⌊T⌋₊:ℕ):ℝ)^2+spanMass p B ⌊T⌋₊) :
    primeMean X f ≤ L₀*((sqrt (X:ℝ)+1)/X.primeCounting)+4/T+(4+288/c)*(B/T^2) := by
  let r := ⌊T⌋₊
  have rp : 0<r := Nat.floor_pos.mpr tp
  have tr : (r:ℝ)≤T := Nat.floor_le (by linarith)
  have half : T/2<(r:ℝ) := Nat.div_two_lt_floor tp
  have hT : 0<T := by linarith
  have rr : (0:ℝ)<r := Nat.cast_pos.mpr rp
  have x : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have cx := mul_pos cp x
  have pl := cx.trans_le primeLower
  have L : 0≤log (2*(B:ℝ)+1) := log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) B])
  have first : 2/(r:ℝ)≤4/T := (div_le_div_iff₀ rr hT).mpr (by linarith)
  have r2 := pow_le_pow_left₀ (show 0≤T/2 by positivity) half.le 2
  have second : (B:ℝ)/(r:ℝ)^2≤4*(B/T^2) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos rr) (sq_pos_of_pos hT)]
    nlinarith only [mul_le_mul_of_nonneg_right r2 (Nat.cast_nonneg (α:=ℝ) B)]
  let cost := 288*B*(r:ℝ)^3*log (2*(B:ℝ)+1)
  have nc : 0≤cost := by dsimp only [cost];positivity
  have fd := div_le_div_of_nonneg_left nc cx primeLower
  have step : cost/(c*X)≤288/c*(B/T^2) := by
    rw [div_mul_div_comm,div_le_div_iff₀ cx (mul_pos cp (sq_pos_of_pos hT))]
    have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rr.le tr 3) L
    have sq := mul_le_mul_of_nonneg_right w (sq_nonneg T)
    have push := mul_le_mul_of_nonneg_right (show (r:ℝ)^3*log (2*(B:ℝ)+1)*T^2≤X by
      linarith only [sq,width]) (show 0≤288*(B:ℝ)*c by positivity)
    dsimp only [cost];linarith only [push]
  have raw := mean_from_span_bound large bp rp f nn lowCap highCap
  change _≤L₀*((sqrt (X:ℝ)+1)/X.primeCounting)+(2/(r:ℝ)+B/(r:ℝ)^2)+cost/(X.primeCounting*log X) at raw
  linarith only [raw,first,second,fd.trans step]

theorem calibrated_mean {X B : ℕ} (large : 2≤X) (bp : 0<B) {T c : ℝ} (tp : 1≤T) (cp : 0<c)
    (primeLower : c*X≤X.primeCounting*log X) (width : T^5*log (2*(B:ℝ)+1)≤X)
    (b : ℕ→ℕ) (limit : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → b p≤B) :
    primeMean X (fun p => maximalLoss p (b p)) ≤
      (sqrt (X:ℝ)+1)/X.primeCounting+4/T+(4+288/c)*(B/T^2) := by
  have pos := Nat.floor_pos.mpr tp
  simpa only [one_mul] using calibrate_collision_budget large bp tp cp primeLower width
    (fun p => maximalLoss p (b p)) (by norm_num : (0:ℝ)≤1) (fun p _ _ => maximal_le_one p _)
    (fun p hp hi => (maximal_mono p (limit p hp hi)).trans
      (maximal_span_bound (Nat.mem_primesLE.mp hp).2 pos))

theorem chebyshev_denominator : ∀ᶠ X : ℕ in atTop, log 2/2*(X:ℝ)≤X.primeCounting*log X := by
  have little := Real.isLittleO_log_id_atTop.bound (show 0<log 2/4 by positivity)
  have shift : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  filter_upwards [shift.eventually little,eventually_ge_atTop 2] with X he hx
  have x : (1:ℝ)<X := by exact_mod_cast hx
  have pr := Chebyshev.pi_ge X
  rw [div_le_iff₀ (log_pos x)] at pr
  simp only [id_eq,Real.norm_eq_abs] at he
  rw [abs_of_pos (by linarith : 0<(X:ℝ)+1)] at he
  have lp : 0<log 2 := log_pos (by norm_num)
  linarith only [le_abs_self (log ((X:ℝ)+1)),he,pr,mul_le_mul_of_nonneg_left x.le lp.le]

theorem small_prime_mass :
    Tendsto (fun X : ℕ => (sqrt (X:ℝ)+1)/X.primeCounting) atTop (𝓝 0) := by
  have dec : Tendsto (fun X : ℕ => log X/sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have up := (dec.const_mul 2).div_const (log 2/2)
  simp only [mul_zero,zero_div] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [chebyshev_denominator,eventually_ge_atTop 2] with X pr hx
    have x : (1:ℝ)<X := by exact_mod_cast hx
    have xx : (0:ℝ)<X := by linarith
    have s := sqrt_pos.mpr xx
    have lp := log_pos x
    have c : (0:ℝ)<log 2/2 := by positivity
    have pp := pos_of_mul_pos_left ((mul_pos c xx).trans_le pr) lp.le
    have one : 1≤sqrt (X:ℝ) := one_le_sqrt.mpr x.le
    change (sqrt (X:ℝ)+1)/X.primeCounting≤(2*(log X/sqrt X))/(log 2/2)
    rw [div_le_div_iff₀ pp c]
    apply le_of_mul_le_mul_right (a:=sqrt (X:ℝ)) _ s
    have pay := mul_le_mul_of_nonneg_right (show sqrt (X:ℝ)+1≤2*sqrt X by linarith) c.le
    have eq := Real.mul_self_sqrt xx.le
    have term : (2*(log (X:ℝ)/sqrt X)*X.primeCounting)*sqrt X =
        2*((X.primeCounting:ℝ)*log X) := by field_simp
    rw [term]
    calc _ ≤ (2*sqrt (X:ℝ)*(log 2/2))*sqrt X := mul_le_mul_of_nonneg_right pay s.le
         _ = 2*((log 2/2)*X) := by nlinarith only [congrArg (fun y : ℝ => 2*(log 2/2)*y) eq]
         _ ≤ _ := by linarith only [pr]

#print axioms calibrate_collision_budget
#print axioms calibrated_mean
#print axioms chebyshev_denominator
#print axioms small_prime_mass
end
end Erdos478.MaximalWindows