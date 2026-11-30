import Erdos478DoubledFallingMidpoints
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Polynomial.Basic

/-! Half-integer evaluations of the real falling factorial have size
greater than one. Consecutive such evaluations have opposite signs. -/
namespace Erdos478.MultiplicativeErasures
open Finset Polynomial
noncomputable section

def halfGrid (i : ℕ) : ℝ := (i:ℝ)-1/2

theorem half_grid_evaluation (k i : ℕ) :
    (descPochhammer ℝ k).eval (halfGrid i)*2^k = (doubledFalling k (2*(i:ℤ)-1):ℝ) := by
  induction k with
  | zero => simp [doubledFalling]
  | succ k ih =>
    have step : doubledFalling (k+1) (2*(i:ℤ)-1)=
        doubledFalling k (2*(i:ℤ)-1)*(2*(i:ℤ)-1-2*(k:ℤ)) := by
      simp [doubledFalling,prod_range_succ]
    rw [descPochhammer_succ_right,eval_mul,eval_sub,eval_X,eval_natCast,pow_succ,step,Int.cast_mul,←ih]
    push_cast
    dsimp [halfGrid]
    ring

theorem half_grid_abs_gt_one {k : ℕ} (large : 6≤k) (i : ℕ) :
    1 < |(descPochhammer ℝ k).eval (halfGrid i)| := by
  have natBound := midpoint_exceeds_perturbation large i
  have realBound : (2:ℝ)^k < |(doubledFalling k (2*(i:ℤ)-1):ℝ)| := by
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast natBound
  rw [←half_grid_evaluation,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^k)] at realBound
  exact (lt_of_mul_lt_mul_right (by simpa only [one_mul] using realBound : 1*(2:ℝ)^k<_) (by positivity))

theorem falling_shift_identity (k : ℕ) (x : ℝ) :
    (descPochhammer ℝ k).eval (x+1)*(x+1-k)=(x+1)*(descPochhammer ℝ k).eval x := by
  have l := congrArg (Polynomial.eval (x+1)) (descPochhammer_succ_left ℝ k)
  have r := congrArg (Polynomial.eval (x+1)) (descPochhammer_succ_right ℝ k)
  simpa only [eval_mul,eval_X,eval_comp,eval_sub,eval_one,eval_natCast,add_sub_cancel_right] using r.symm.trans l

#print axioms half_grid_evaluation
#print axioms half_grid_abs_gt_one
#print axioms falling_shift_identity
end
end Erdos478.MultiplicativeErasures
