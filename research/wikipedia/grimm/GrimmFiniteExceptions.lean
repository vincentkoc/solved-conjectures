import GrimmTiltedProduct

/-! A finite exceptional-set estimate with a free Rankin parameter. -/
namespace Grimm.SmoothIntervals
open Finset Real

theorem finite_exception_bound {X k : ℕ} (hk : 2 ≤ k) (hkX : k ≤ X)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    ((failures X k).card:ℝ)/X ≤
      2*exp (log k - d*log X + 4*exp (1+d*log k)*log (1+log k)) := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  let s := 1-d
  have sp : 0<s := by dsimp [s]; linarith
  let E := 4*exp (1+d*log k)*log (1+log k)
  have smooth := rankin (X+k) k sp
  have bound := tilted_product hk hd hd'
  change _ ≤ exp E at bound
  have base : ((X+k:ℕ):ℝ)^s ≤ 2*(X:ℝ)^s := by
    calc _ ≤ (2*(X:ℝ))^s := by
           apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ sp.le
           push_cast
           have le : (k:ℝ) ≤ X := by exact_mod_cast hkX
           linarith
         _ = (2:ℝ)^s*(X:ℝ)^s := Real.mul_rpow (by norm_num) xp.le
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg xp.le _)
           calc (2:ℝ)^s ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [s];linarith)
                _ = _ := Real.rpow_one 2
  have card : ((failures X k).card:ℝ) ≤ (k:ℝ)*(Nat.smoothNumbersUpTo (X+k) k).card := by
    exact_mod_cast failures_le_smooth X k
  have c := card.trans (mul_le_mul_of_nonneg_left (smooth.trans
    (mul_le_mul base bound (Finset.prod_nonneg (fun p hp => by
      apply inv_nonneg.mpr
      have prime := Nat.prime_of_mem_primesBelow hp
      apply sub_nonneg.mpr
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast prime.one_lt.le) (by linarith)))
      (by positivity))) kp.le)
  rw [div_le_iff₀ xp]
  change _ ≤ 2*exp (log k-d*log X+E)*X
  apply c.trans_eq
  rw [Real.rpow_def_of_pos xp,Real.exp_add,Real.exp_sub,Real.exp_log kp,
    show log (X:ℝ)*s = log X - d*log X by dsimp [s];ring,
    Real.exp_sub, Real.exp_log xp]
  ring

#print axioms Grimm.SmoothIntervals.finite_exception_bound
end Grimm.SmoothIntervals
