import Mathlib

/-! Comparison with the squared coefficient 162/65 of the order-130 strict seed. -/
namespace Green33WeightedFrontier

theorem record_cutoff {M e K P : ℝ} (positive : 0<M) (kp : 0≤K) (pp : 0≤P)
    (core : 2*(M-e)<K^2) (charge : 2*e≤P^2) (mixed : 4*e≤(K+P)^2)
    (record : 65*(K+P)^2≤162*M) : 65*e<M := by
  by_contra! many
  have upper : 65*e≤64*M := by linarith
  have room : 0≤M-e := by linarith
  have product := mul_nonneg (show 0≤65*e-M by linarith) (show 0≤64*M-65*e by linarith)
  have limit : 65*(K*P)<16*M := by nlinarith only [core,charge,record]
  have lsq := mul_self_lt_mul_self (show 0≤65*(K*P) by positivity) limit
  have rsq := mul_le_mul core.le charge (by linarith : 0≤2*e) (sq_nonneg K)
  nlinarith only [product,lsq,rsq]

#print axioms record_cutoff
end Green33WeightedFrontier
