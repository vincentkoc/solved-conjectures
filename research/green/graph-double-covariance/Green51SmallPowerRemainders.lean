import Mathlib.Tactic

/-! # Uniform first-order expansion of a small base perturbation -/

open scoped Pointwise

namespace Green51GraphDoubleCovariance

theorem power_barrier (x : ℝ) (hx : 0≤x) (n : ℕ) :
    (1+x)^n*(1-(n:ℝ)*x)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg (show 0≤(n:ℝ)+1 by positivity) (sq_nonneg x)]

theorem power_two {x : ℝ} {n : ℕ} (small : (n:ℝ)*|x|≤1/2) : |(1+x)^n|≤2 := by
  have br := power_barrier |x| (abs_nonneg _) n
  have pos : 0≤(1+|x|)^n := by positivity
  have le : (1+|x|)^n≤2 := by
    nlinarith only [br,mul_nonneg pos (sub_nonneg.mpr small)]
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [abs_one] using abs_add_le 1 x) n).trans le

theorem power_deviations (x : ℝ) (n : ℕ) (small : (n:ℝ)*|x|≤1/2) :
    |(1+x)^n-1|≤2*n*|x| ∧ |(1+x)^n-1-(n:ℝ)*x|≤(n*|x|)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sm : (n:ℝ)*|x|≤1/2 := by
      rw [Nat.cast_succ] at small;nlinarith [abs_nonneg x]
    obtain ⟨a,b⟩ := ih sm
    have v := power_two sm
    rw [pow_succ,Nat.cast_succ]
    constructor
    · rw [show (1+x)^n*(1+x)-1=((1+x)^n-1)+(1+x)^n*x by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      nlinarith only [a,mul_le_mul_of_nonneg_right v (abs_nonneg x)]
    · rw [show (1+x)^n*(1+x)-1-((n:ℝ)+1)*x=((1+x)^n-1-n*x)+((1+x)^n-1)*x by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      nlinarith only [b,mul_le_mul_of_nonneg_right a (abs_nonneg x),sq_nonneg |x|]

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.power_barrier
#print axioms Green51GraphDoubleCovariance.power_two
#print axioms Green51GraphDoubleCovariance.power_deviations
