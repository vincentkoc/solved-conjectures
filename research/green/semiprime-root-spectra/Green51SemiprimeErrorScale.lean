import Green51SeparatedSemiprimeFailures
import Green51SecondaryPrimeMass
import Green51PrimeColumnRates

/-! # Prime number theorem bounds for the comparable-factor error -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Filter Topology Real Finset Green51RootSizeSieve Green51OrdinaryPrimeSpectra

theorem secondary_upper (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, ((remainder X).card:ℝ)*(log X)^2/X≤8300 := by
  obtain ⟨N,_,rate⟩ := column_cutoffs pnt
  have z : Tendsto (fun X : ℕ => (82:ℝ)*(log X)^2/X) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_div_assoc] using (((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (82:ℝ))
  have constSmall := z.eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [sqrt_grows.eventually (eventually_ge_atTop (max N 2)),
    eventually_ge_atTop 1,constSmall] with X large one tiny
  let Y := (128*X).sqrt
  have inc : (40*X).sqrt≤Y := Nat.sqrt_le_sqrt (by omega)
  have ytwo : 2≤(40*X).sqrt := le_trans (le_max_right ..) large
  have ybig : N≤Y := (le_trans (le_max_left ..) large).trans inc
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have up : (1:ℝ)<(40*X).sqrt := by exact_mod_cast (show 1<(40*X).sqrt by omega)
  have hl : log (X:ℝ) ≤ 4*log (Y:ℝ) := (sqrt_log_control xp up).trans (by gcongr)
  have hπ := (rate Y ybig).2
  have A : (Y.primeCounting:ℝ)*log X ≤ 8*(Y:ℝ) := by
    calc
      _ ≤ (Y.primeCounting:ℝ)*(4*log (Y:ℝ)) := by gcongr
      _ ≤ _ := by linarith only [hπ]
  have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast one)
  have sq := mul_self_le_mul_self (show 0≤(Y.primeCounting:ℝ)*log X by positivity) A
  have lim : (Y:ℝ)^2≤128*X := by exact_mod_cast Nat.sqrt_le' (128*X)
  have pc : (Y.primeCounting:ℝ)^2*(log X)^2/X≤8192 := by
    apply (div_le_iff₀ xp).mpr
    nlinarith only [sq,lim]
  have e : ((remainder X).card:ℝ)≤82+(Y.primeCounting:ℝ)^2 := by exact_mod_cast finite_remainder X
  have ez := mul_le_mul_of_nonneg_right e (show 0≤(log X)^2/(X:ℝ) by positivity)
  change 82*(log X)^2/(X:ℝ)<1 at tiny
  ring_nf at ez tiny pc ⊢
  linarith only [ez,tiny,pc]

theorem secondary_lower (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((remainder X).card:ℝ)*(log X)^2/X := by
  have low := ((interval_product_rate pnt).comp sqrt_input_grows).eventually_const_lt
    (by norm_num : (1/24:ℝ)<1/12)
  filter_upwards [low,sqrt_input_grows.eventually (eventually_ge_atTop 30)] with X hlo big
  let y := X.sqrt
  let P := (y/2).primeCounting-(y/3).primeCounting
  let Q := y.primeCounting-(y/2).primeCounting
  have w : (1/24:ℝ) < ((P:ℝ)*Q)*(log y)^2/(y:ℝ)^2 := hlo
  have rc : (P:ℝ)*Q≤(remainder X).card := by exact_mod_cast pair_lower (Nat.sqrt_le' X) big
  have yp : (1:ℝ)<y := by exact_mod_cast (show 1<y by dsimp [y]; omega)
  have ys : (y:ℝ)^2≤X := by exact_mod_cast Nat.sqrt_le' X
  have xp : (0:ℝ)<X := by nlinarith
  have xo : (X:ℝ)≤4*(y:ℝ)^2 := by
    have h : X<(y+1)*(y+1) := Nat.lt_succ_sqrt X
    have h' : (X:ℝ)<((y:ℝ)+1)*((y:ℝ)+1) := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0≤(y:ℝ)-1 by linarith) (show 0≤3*(y:ℝ)+1 by linarith)]
  have lg := log_le_log (show 0<(y:ℝ)^2 by positivity) ys
  rw [log_pow] at lg
  have ly := log_pos yp
  have co : 4*(log y)^2≤(log X)^2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0≤2*log y) (by simpa using lg : 2*log y≤log X)]
  have cmp : (log y)^2/(y:ℝ)^2 ≤ (log X)^2/(X:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) xp).mpr
    calc
      _ ≤ (log y)^2*(4*(y:ℝ)^2) := by gcongr
      _ = 4*(log y)^2*(y:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  calc
    (1/24:ℝ) ≤ ((P:ℝ)*Q)*((log y)^2/(y:ℝ)^2) := by simpa [mul_div_assoc] using w.le
    _ ≤ ((remainder X).card:ℝ)*((log X)^2/(X:ℝ)) := by gcongr
    _ = _ := by ring

theorem secondary_range (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((remainder X).card:ℝ)*(log X)^2/X ∧
      ((remainder X).card:ℝ)*(log X)^2/X≤8300 :=
  (secondary_lower pnt).and (secondary_upper pnt)

theorem negligible (pnt : PrimeCountLaw) :
    Tendsto (fun X : ℕ => ((remainder X).card:ℝ)*log X/X) atTop (𝓝 0) := by
  have logs := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' _ _ ((tendsto_const_nhds (f:=atTop) (x:=(8300:ℝ))).div_atTop logs)
  · filter_upwards [eventually_ge_atTop 1] with X one
    have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast one)
    positivity
  · filter_upwards [secondary_upper pnt,eventually_ge_atTop 2] with X bound two
    have lp := log_pos (show (1:ℝ)<X by exact_mod_cast (show 1<X by omega))
    change ((remainder X).card:ℝ)*log X/X ≤ 8300/log (X:ℝ)
    apply (le_div_iff₀ lp).mpr
    calc
      _ = ((remainder X).card:ℝ)*(log X)^2/X := by ring
      _ ≤ 8300 := bound

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.secondary_upper
#print axioms Green51SemiprimeReadouts.secondary_lower
#print axioms Green51SemiprimeReadouts.secondary_range
#print axioms Green51SemiprimeReadouts.negligible
