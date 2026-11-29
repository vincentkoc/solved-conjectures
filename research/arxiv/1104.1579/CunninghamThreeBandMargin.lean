import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The numerical margin for three discrete divisor bands in the lower sieve. -/
namespace CunninghamChain.ThreeFactor
open Real

/-- The lower Rosser coefficient at 23/6 exceeds the combined costs of
the three upper sieves at 15/6, 11/6 and 7/6. -/
theorem three_band_margin {A : ℝ} (positive : 0<A) :
    (5/8:ℝ)*(A/(15/6))*log (8/6)+(1/2:ℝ)*(A/(11/6))*log (12/8)+
      (1/4:ℝ)*(A/(7/6))*log (16/12) < A/(23/6)*log (17/6) := by
  have h₁ : 7*log (4/3) < 2*log (17/6) := by
    have h := log_lt_log (by positivity : 0<(4/3:ℝ)^7)
      (by norm_num : (4/3:ℝ)^7 < (17/6)^2)
    simpa only [log_pow,Nat.cast_ofNat] using h
  have h₂ : 5*log (3/2) < 2*log (17/6) := by
    have h := log_lt_log (by positivity : 0<(3/2:ℝ)^5)
      (by norm_num : (3/2:ℝ)^5 < (17/6)^2)
    simpa only [log_pow,Nat.cast_ofNat] using h
  have pos := log_pos (by norm_num : (1:ℝ)<17/6)
  rw [show (8/6:ℝ)=4/3 by norm_num,show (12/8:ℝ)=3/2 by norm_num,
    show (16/12:ℝ)=4/3 by norm_num]
  have base : (5/8:ℝ)/(15/6)*log (4/3) + (1/2:ℝ)/(11/6)*log (3/2) +
      (1/4:ℝ)/(7/6)*log (4/3) < 1/(23/6)*log (17/6) := by linarith
  calc
    _ = A*((5/8:ℝ)/(15/6)*log (4/3)+(1/2:ℝ)/(11/6)*log (3/2)+
        (1/4:ℝ)/(7/6)*log (4/3)) := by ring
    _ < A*(1/(23/6)*log (17/6)) := mul_lt_mul_of_pos_left base positive
    _ = _ := by ring

#print axioms three_band_margin
end CunninghamChain.ThreeFactor
