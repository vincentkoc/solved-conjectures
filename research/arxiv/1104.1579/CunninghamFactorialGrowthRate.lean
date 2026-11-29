import CunninghamFactorialRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An unconditional square-root error for the excess over the
primitive-root part of the factorial. -/
namespace CunninghamChain.PairedFixedDivisor
open Real
noncomputable section

theorem factorial_growth_rate {k : ℕ} (positive : 0<k) :
    |log (excessFactor k)-(k:ℝ)*liftingConstant| ≤
      42*sqrt k*(1+log (k+1:ℕ)) := by
  let r := k.sqrt+1
  have hroot : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have hr : 2 ≤ r := by dsimp [r];omega
  have rk : r ≤ k+1 := Nat.add_le_add_right (Nat.sqrt_le_self k) 1
  have sq : k<r^2 := Nat.lt_succ_sqrt' k
  have X : 0<(k:ℝ) := Nat.cast_pos.mpr positive
  have R : 0<(r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (k:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast sq.le
  have rt : (r:ℝ) ≤ 2*sqrt k := by
    have h := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' k :
      (k.sqrt:ℝ)^2 ≤ k)
    dsimp [r]
    push_cast
    have lo : (1:ℝ) ≤ k.sqrt := by exact_mod_cast hroot
    linarith
  let L : ℝ := 1+log (k+1:ℕ)
  have nn : 0 ≤ log (k+1:ℕ) := log_natCast_nonneg _
  have Ln : 0 ≤ L := by dsimp [L];linarith
  have lb := Real.natLog_le_logb k 2
  rw [Real.logb] at lb
  have log2p := Real.log_pos (by norm_num : (1:ℝ)<2)
  push_cast at lb
  have mul := (le_div_iff₀ log2p).mp lb
  have kl : log k ≤ log (k+1:ℕ) := Real.log_le_log X (by exact_mod_cast Nat.le_succ k)
  have p2 : (1:ℝ) ≤ 2*log 2 := by linarith [Real.log_two_gt_d9]
  have logbound : (2*(Nat.log 2 k+1:ℕ)+1:ℝ) ≤ 4*L := by
    have h := mul_le_mul_of_nonneg_left p2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 k))
    dsimp [L];rw [Nat.cast_add_one];nlinarith
  have four : log 4 ≤ 4 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have first : (2*(Nat.log 2 k+1:ℕ)+1:ℝ)*log 4*r ≤ 16*r*L := by
    have h := mul_le_mul logbound four (by positivity) (by positivity)
    calc
      _ ≤ ((4*L)*4)*r := mul_le_mul_of_nonneg_right h R.le
      _ = _ := by ring
  have div : k/r ≤ r := (Nat.div_lt_iff_lt_mul (by omega : 0<r)).mpr
    (show k < (r+1)*r by nlinarith [sq]) |> Nat.le_of_lt_succ
  have second : ((k/r:ℕ):ℝ)*log (k+1:ℕ) ≤ (r:ℝ)*L := by
    exact mul_le_mul (by exact_mod_cast div) (by dsimp [L];linarith) nn R.le
  have logR : log r ≤ log (k+1:ℕ) := Real.log_le_log R (by exact_mod_cast rk)
  have third : (4*(k:ℝ))*tailPotential r ≤ 4*(r:ℝ)*L := by
    have kr : (k:ℝ)/r ≤ r := (div_le_iff₀ R).mpr (by nlinarith [hq])
    have b := mul_le_mul kr (show log r+1 ≤ L by dsimp [L];linarith)
      (by have := log_natCast_nonneg r;linarith) R.le
    dsimp [tailPotential]
    rw [show (4*(k:ℝ))*((log r+1)/r)=4*(((k:ℝ)/r)*(log r+1)) by ring]
    linarith
  have all := factorial_remainder hr rk sq
  have cap := mul_le_mul_of_nonneg_right rt Ln
  change _ ≤ 42*sqrt k*L
  nlinarith [all,first,second,third,cap]

#print axioms factorial_growth_rate
end
end CunninghamChain.PairedFixedDivisor
