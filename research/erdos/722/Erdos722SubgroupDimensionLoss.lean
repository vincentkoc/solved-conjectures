import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The exponent of a binary subgroup profile -/

namespace Erdos722.SlopeLimit
open Real
noncomputable section

def powTwo (x : ℝ) : ℝ := exp (x*log 2)

theorem powTwo_add (a b : ℝ) : powTwo (a+b)=powTwo a*powTwo b := by
  simp only [powTwo,add_mul,exp_add]

theorem powTwo_sub (a b : ℝ) : powTwo (a-b)=powTwo a/powTwo b := by
  simp only [powTwo,sub_mul,exp_sub]

theorem powTwo_pos (a : ℝ) : 0<powTwo a := exp_pos _

theorem powTwo_nat (n : ℕ) : powTwo n=(2:ℝ)^n := by
  simp [powTwo,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

/-- The part of the exponent determined by the three remaining axis dimensions. -/
def axisLoss (u v w : ℝ) :=
  u^2+v^2+w^2+(u-v)^2+(u-w)^2+(v-w)^2

def loss (d k t u v w : ℝ) :=
  (2*d*(k+t)+(k-t)^2+axisLoss u v w)/4

theorem loss_swap (d k t u v w : ℝ) : loss d k t u v w=loss d t k u v w := by
  unfold loss
  ring

/-- In ambient dimension d the normalized exponent separates the common
intersection and the codimension of the span symmetrically. -/
theorem exponent_identity (k t u v w h : ℝ) :
    let s := u+v+w+2*h
    let d := k+t+s
    let a := u+h
    let b := v+h
    let c := w+h
    d*k+a*h+b*h+c*h+(t+s)*s-(k*k+h*h+a*a+b*b+c*c) =
      3*d^2/4-loss d k t u v w := by
  dsimp [loss,axisLoss]
  ring

theorem axisLoss_ge (u v w : ℝ) : u^2+v^2+w^2≤axisLoss u v w := by
  unfold axisLoss
  nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]

#print axioms exponent_identity
end
end Erdos722.SlopeLimit