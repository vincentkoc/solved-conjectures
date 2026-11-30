import Mathlib.Tactic

/-! Transferring additive errors in the weighted table to a relative error among ordinary primes. -/
namespace Arxiv.«2211.10788».PrimeRotation

theorem normalized_prime_error {u U V A v : ℝ} (up : 0<u) (small : u≤1/8) (one : 1≤A)
    (mass : |V-A|≤u*A) (lower : V≤U+u) (upper : (1-u)*U≤V+2*u)
    (norm : |v-1|≤u) : |U/(A*v)-1|≤14*u := by
  have an : 0<A := by linarith
  have ln : 1/2≤v := by linarith only [(abs_le.mp norm).1,small]
  have pos : 0<A*v := mul_pos an (by linarith)
  have ua : u≤u*A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left one up.le
  have low : A-2*u*A≤U := by linarith only [(abs_le.mp mass).1,lower,ua]
  have high : U≤(1+6*u)*A := by
    apply le_of_mul_le_mul_left (a:=1-u) _ (by linarith)
    have pay : 6*u^2≤2*u := by nlinarith only [mul_le_mul_of_nonneg_right small up.le,up]
    nlinarith only [upper,(abs_le.mp mass).2,ua,mul_le_mul_of_nonneg_right pay an.le]
  have n1 := mul_le_mul_of_nonneg_left (abs_le.mp norm).1 an.le
  have n2 := mul_le_mul_of_nonneg_left (abs_le.mp norm).2 an.le
  have pay := mul_le_mul_of_nonneg_left ln (mul_nonneg up.le an.le)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pos]
    nlinarith only [low,n2,pay,ua,up]
  · rw [sub_le_iff_le_add,div_le_iff₀ pos]
    nlinarith only [high,n1,pay]

#print axioms normalized_prime_error
end Arxiv.«2211.10788».PrimeRotation
