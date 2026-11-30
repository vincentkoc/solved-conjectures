import Green51CovarianceParameters

/-! # Exact ratios of row avoidance probabilities -/

open scoped Pointwise

namespace Green51GraphDoubleCovariance

theorem same_factor {q : ℝ} (h : 1<q) (r : ℕ) :
    same_miss q r=(one_miss q r)^2*(1-1/(q-1)^2)^(2*r) := by
  have qn : q≠0 := by linarith
  have yn : q-1≠0 := by linarith
  have sw (x : ℝ) (n : ℕ) : (x^n)^2=(x^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [same_miss,one_miss,sw,←mul_pow]
  congr 1
  field_simp
  <;> ring

theorem cross_factor {q : ℝ} (h : 1<q) (r : ℕ) :
    cross_miss q r=(one_miss q r)^2*(1+1/(q-1)^3)^r := by
  have qn : q≠0 := by linarith
  have yn : q-1≠0 := by linarith
  rw [cross_miss,one_miss,←pow_mul,show 2*r*2=4*r by omega,pow_mul,←mul_pow]
  congr 1
  field_simp
  <;> ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.same_factor
#print axioms Green51GraphDoubleCovariance.cross_factor
