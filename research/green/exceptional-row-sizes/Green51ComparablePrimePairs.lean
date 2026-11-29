import Green51DilatedPrimeCounts

/-! # The comparable-prime remainder is negligible on the prime number scale -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Filter Topology Real

theorem sqrt_grows : Tendsto (fun X : ℕ => (40*X).sqrt) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (j*j)] with X hx
  exact Nat.le_sqrt.mpr (by omega)

theorem sqrt_log_control {X : ℕ} (xp : (0:ℝ)<X) (yp : (1:ℝ)<(40*X).sqrt) :
    log (X:ℝ) ≤ 4*log ((40*X).sqrt:ℝ) := by
  let Y := fun x : ℕ => (40*x).sqrt
  have hy : 2≤Y X := by
    have z : 1<Y X := by exact_mod_cast yp
    omega
  have yn : X≤Y X ^ 4 := by
    have hit := Nat.lt_succ_sqrt (40*X)
    change 40*X<(Y X+1)*(Y X+1) at hit
    have h2 : Y X+1≤Y X*Y X := by nlinarith [Nat.zero_le ((Y X)-2), Nat.mul_le_mul hy hy]
    have h4 := Nat.mul_le_mul h2 h2
    nlinarith only [hit,h4]
  have hl := log_le_log xp (show (X:ℝ)≤(Y X:ℝ)^4 by exact_mod_cast yn)
  rw [log_pow] at hl
  simpa [Y] using hl

theorem sqrt_pair_rate (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => (((40*X).sqrt.primeCounting:ℝ)^2)*log X/X) atTop (𝓝 0) := by
  let Y := fun X : ℕ => (40*X).sqrt
  have big : Tendsto Y atTop atTop := sqrt_grows
  have a := pnt.comp big
  have b := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp big)
  have lim := ((a.pow 2).div_atTop b).const_mul 160
  simp only [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_ge_atTop 1] with X hx
    have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)
    positivity
  · filter_upwards [eventually_ge_atTop 1,big.eventually (eventually_ge_atTop 2)] with X hx hy
    have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    have yp : (1:ℝ)<Y X := by exact_mod_cast (show 1<Y X by omega)
    have ly := log_pos yp
    have ysq : (Y X:ℝ)^2≤40*X := by exact_mod_cast Nat.sqrt_le' (40*X)
    have hl := sqrt_log_control xp yp
    have h : log X/(X:ℝ) ≤ 160*log (Y X)/(Y X:ℝ)^2 := by
      apply (div_le_div_iff₀ xp (by positivity)).mpr
      calc
        log X*(Y X:ℝ)^2 ≤ (4*log (Y X))*(Y X:ℝ)^2 := by gcongr
        _ ≤ (4*log (Y X))*(40*X) := by gcongr
        _ = _ := by ring
    change ((Y X).primeCounting:ℝ)^2*log X/X ≤ 160*((((Y X).primeCounting:ℝ)*log (Y X)/(Y X:ℝ))^2/log (Y X))
    calc
      _ = ((Y X).primeCounting:ℝ)^2*(log X/X) := by ring
      _ ≤ ((Y X).primeCounting:ℝ)^2*(160*log (Y X)/(Y X:ℝ)^2) := by gcongr
      _ = _ := by field_simp [ly.ne']

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.sqrt_grows
#print axioms Green51RootSizeSieve.sqrt_log_control
#print axioms Green51RootSizeSieve.sqrt_pair_rate
