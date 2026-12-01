import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exponential control of a single revealed Bernoulli coordinate. -/
namespace Erdos478.ThinnedImages

theorem exp_quadratic {x : ℝ} (small : |x|≤1) : Real.exp x≤1+x+x^2 := by
  have h := (le_abs_self (Real.exp x-1-x)).trans (Real.abs_exp_sub_one_sub_id_le small)
  linarith

theorem centered_branch {s t x y c : ℝ} (s0 : 0≤s) (s1 : s≤1) (step : |y-x|≤c) (scale : |t| *c≤1) :
    (1-s)*Real.exp (t*x)+s*Real.exp (t*y)≤Real.exp (t*((1-s)*x+s*y)+(t*c)^2) := by
  let a := -s*(y-x)
  let b := (1-s)*(y-x)
  let z := (1-s)*x+s*y
  have ap : |a|≤c := by dsimp [a];rw [abs_mul,abs_neg,abs_of_nonneg s0];exact (mul_le_of_le_one_left (abs_nonneg _) s1).trans step
  have bp : |b|≤c := by
    dsimp [b]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr s1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-s≤1)).trans step
  have small {v : ℝ} (h : |v|≤c) : Real.exp (t*v)≤1+t*v+(t*c)^2 := by
    have bound := mul_le_mul_of_nonneg_left h (abs_nonneg t)
    have ax : |t*v|≤1 := (abs_mul t v ▸ bound).trans scale
    apply (exp_quadratic ax).trans
    have sq := mul_self_le_mul_self (abs_nonneg (t*v)) (show |t*v|≤|t*c| by
      rw [abs_mul,abs_mul,abs_of_nonneg ((abs_nonneg _).trans h)];exact bound)
    nlinarith [sq_abs (t*v),sq_abs (t*c)]
  have lin : (1-s)*a+s*b=0 := by dsimp [a,b];ring
  have tilt : (1-s)*Real.exp (t*a)+s*Real.exp (t*b)≤Real.exp ((t*c)^2) := by
    calc
      _ ≤ (1-s)*(1+t*a+(t*c)^2)+s*(1+t*b+(t*c)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (small ap) (sub_nonneg.mpr s1)) (mul_le_mul_of_nonneg_left (small bp) s0)
      _ = (t*c)^2+1 := by linear_combination t*lin
      _ ≤ _ := Real.add_one_le_exp _
  have xx : t*x=t*z+t*a := by dsimp [z,a];ring
  have yy : t*y=t*z+t*b := by dsimp [z,b];ring
  rw [xx,yy,Real.exp_add,Real.exp_add,Real.exp_add]
  change _≤Real.exp (t*z)*Real.exp ((t*c)^2)
  calc
    _ = Real.exp (t*z)*((1-s)*Real.exp (t*a)+s*Real.exp (t*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left tilt (Real.exp_pos _).le

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.exp_quadratic
#print axioms Erdos478.ThinnedImages.centered_branch
