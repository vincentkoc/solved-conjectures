import HyperperfectCofactorDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Choosing a divisor exponent and a smooth cutoff on the same scale -/

open Real
namespace HyperperfectNumber.Population

private theorem two_pow_le_exp (n : ℕ) : ((2^n:ℕ):ℝ) ≤ exp (n:ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,←exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _

theorem divisor_exponent {X : ℕ} (xu : 200 ≤ log (log X)) :
    ∃ K : ℕ, 2 ≤ K ∧ log (log X)/200 ≤ (K:ℝ) ∧ (K:ℝ) ≤ log (log X)/100 ∧
      2^(2^(30*K)) ≤ X := by
  let u := log (log X)
  let K := ⌊u/100⌋₊
  have up : 200 ≤ u := xu
  have lower : 2 ≤ K := Nat.le_floor (by linarith only [up] : (2:ℝ) ≤ u/100)
  have hi : (K:ℝ) ≤ u/100 := Nat.floor_le (by linarith)
  have lo : u/200 ≤ (K:ℝ) := by
    have t := Nat.lt_floor_add_one (u/100)
    change u/100 < (K:ℝ)+1 at t
    linarith
  have Xtwo : 1 < X := by
    by_contra! small
    interval_cases X <;> norm_num at xu
  have xp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have lp : 0 < log X := log_pos (by exact_mod_cast Xtwo)
  have inner : ((2^(30*K):ℕ):ℝ) ≤ log X := by
    calc
      _ ≤ exp ((30*K:ℕ):ℝ) := two_pow_le_exp _
      _ ≤ exp u := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log lp
  refine ⟨K,lower,lo,hi,?_⟩
  exact_mod_cast (two_pow_le_exp (2^(30*K))).trans
    ((exp_le_exp.mpr inner).trans_eq (exp_log xp))

theorem smooth_cutoff {X K : ℕ} (hk : 2 ≤ K) (xp : 0 < (X:ℝ))
    (big : 2 ≤ log X/(K:ℝ)) : ∃ Y : ℕ,
    1 ≤ Y ∧ Y ≤ X ∧ exp (log X/K) ≤ Y ∧ log ((Y:ℝ)+1) ≤ 2*(log X/K) := by
  let v := log X/(K:ℝ)
  let Y := ⌈exp v⌉₊
  have vp : 2 ≤ v := big
  have kr : (2:ℝ) ≤ K := by exact_mod_cast hk
  have kp : (0:ℝ)<K := by linarith
  have ev : 2 ≤ exp v := by linarith [add_one_le_exp v]
  have low : exp v ≤ (Y:ℝ) := Nat.le_ceil _
  have high : (Y:ℝ) < exp v+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have ly : 1 ≤ Y := by exact_mod_cast (show (1:ℝ) ≤ Y by linarith)
  have pair : (Y:ℝ)+1 ≤ exp (2*v) := by
    rw [two_mul,exp_add]
    nlinarith
  have id : v*K=log X := div_mul_cancel₀ _ kp.ne'
  have b : 2*v ≤ log X := by
    rw [←id]
    nlinarith only [mul_nonneg (show 0≤v by linarith) (sub_nonneg.mpr kr)]
  have yx : (Y:ℝ) ≤ (X:ℝ) := (show (Y:ℝ) ≤ exp (2*v) by linarith).trans
    ((exp_le_exp.mpr b).trans_eq (exp_log xp))
  exact ⟨Y,ly,by exact_mod_cast yx,low,(log_le_iff_le_exp (by positivity)).mpr pair⟩

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.divisor_exponent
#print axioms HyperperfectNumber.Population.smooth_cutoff
