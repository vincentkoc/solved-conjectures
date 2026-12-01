import ColossalPrimeExceptionCount
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit bounds for cubic and higher transition levels. -/

set_option pp.fullNames true

open Real

namespace ColossallyAbundantNumber.PrimeTransitions

theorem log_multiple_le_power {t : ℝ} (ht : 0<t) (k : ℕ) : (k:ℝ)*log t ≤ t^k := by
  have h := log_le_sub_one_of_pos (pow_pos ht k)
  rw [log_pow] at h
  linarith

theorem level_estimate {X : ℕ} {t : ℝ} (ht : 1≤t) (eqn : t^48=(X:ℝ)) :
    (levelBound X:ℝ) ≤ 100*t^3 := by
  have tp : 0<t := by linarith
  have xp : 0<(X:ℝ) := eqn ▸ pow_pos tp _
  have tx : 1≤(X:ℝ) := eqn ▸ one_le_pow₀ ht
  have l₂ := one_sub_inv_le_log_of_pos (by norm_num : 0<(2:ℝ))
  norm_num at l₂
  have l₄ := log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
  norm_num at l₄
  have u := Real.natLog_le_logb (2*(X+1)) 2
  rw [Real.logb] at u
  push_cast at u
  have lg : log (2*((X:ℝ)+1)) ≤ log 4 + (48:ℝ)*log t := by
    rw [show (48:ℝ)*log t=log (t^48) by rw [log_pow]; norm_num,←log_mul (by norm_num) (pow_ne_zero 48 tp.ne')]
    apply log_le_log (by positivity)
    rw [eqn]
    linarith
  have le3 := log_multiple_le_power tp 3
  norm_num at le3
  have one := one_le_pow₀ (n:=3) ht
  have a := (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp u
  have b := mul_le_mul_of_nonneg_left l₂ (by positivity : 0≤(Nat.log 2 (2*(X+1)):ℝ))
  unfold levelBound
  push_cast
  linarith only [a,b,lg,l₄,le3,one]

theorem higher_estimate {X : ℕ} {t : ℝ} (ht : 1≤t) (eqn : t^48=(X:ℝ)) :
    (cubicBound X:ℝ)*(levelBound X:ℝ) ≤ 600*t^20 := by
  have tp : 0<t := by linarith
  have lev := level_estimate ht eqn
  have tx : 1≤(X:ℝ) := eqn ▸ one_le_pow₀ ht
  have prod := mul_le_mul lev (show (X:ℝ)+1 ≤ 2*t^48 by rw [eqn]; linarith) (by positivity) (by positivity)
  have cub : (cubicBound X:ℝ) ≤ 6*t^17 := by
    unfold cubicBound
    apply (Nat.floor_le (by positivity)).trans
    apply (rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num : 0<(3:ℝ))).mpr
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ ≤ _ := prod
      _ ≤ (6*t^17)^3 := by nlinarith only [show 0≤t^51 by positivity]
  calc
    _ ≤ (6*t^17)*(100*t^3) := mul_le_mul cub lev (by positivity) (by positivity)
    _ = _ := by ring

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.higher_estimate
