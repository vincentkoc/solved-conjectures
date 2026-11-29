import Green51SecondaryPrimeMass
import Green51ExceptionalPrimeScale

/-! # Sharp order of the exceptions left after removing the seven prime columns -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Filter Topology Real Finset

theorem secondary_bounded (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, ((residualExceptions X).card:ℝ)*(log X)^2/X≤18000 := by
  let Y := fun X : ℕ => (40*X).sqrt
  have large : Tendsto Y atTop atTop := sqrt_grows
  have hi := (pnt.comp large).eventually_lt_const (by norm_num : (1:ℝ)<2)
  have low : Tendsto (fun X : ℕ => (cutoff:ℝ)*(log X)^2/X) atTop (𝓝 0) := by
    have z := ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (cutoff:ℝ)
    simpa [Function.comp_def,mul_div_assoc] using z
  filter_upwards [hi,low.eventually_lt_const (by norm_num : (0:ℝ)<1),
    large.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with X hπ hc hy hx
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have yp : (1:ℝ)<Y X := by exact_mod_cast (show 1<Y X by omega)
  have yn : 0<(Y X:ℝ) := by linarith
  have ly := log_pos yp
  have lx := log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)
  have hl := sqrt_log_control xp yp
  change log (X:ℝ) ≤ 4*log (Y X) at hl
  have sq : (Y X:ℝ)^2≤40*X := by exact_mod_cast Nat.sqrt_le' (40*X)
  change ((Y X).primeCounting:ℝ)*log (Y X)/(Y X:ℝ)<2 at hπ
  have rate := (div_lt_iff₀ yn).mp hπ
  have a : ((Y X).primeCounting:ℝ)*log X≤8*(Y X:ℝ) := by
    calc
      _ ≤ ((Y X).primeCounting:ℝ)*(4*log (Y X)) := by gcongr
      _ ≤ _ := by linarith
  have a2 := mul_self_le_mul_self (show 0≤((Y X).primeCounting:ℝ)*log X by positivity) a
  have small : (((Y X).primeCounting:ℝ)^2*(log X)^2)/X≤2560 := by
    apply (div_le_iff₀ xp).mpr
    nlinarith only [a2,sq]
  have u : ((residualExceptions X).card:ℝ)≤cutoff+7*((Y X).primeCounting:ℝ)^2 := by
    exact_mod_cast residual_upper X
  have v := mul_le_mul_of_nonneg_right u (show 0≤(log X)^2/(X:ℝ) by positivity)
  ring_nf at hc small v ⊢
  linarith only [hc,small,v]

theorem secondary_order (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((residualExceptions X).card:ℝ)*(log X)^2/X ∧
      ((residualExceptions X).card:ℝ)*(log X)^2/X≤18000 :=
  (secondary_positive pnt).and (secondary_bounded pnt)

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.secondary_bounded
#print axioms Green51RootSizeSieve.secondary_order
