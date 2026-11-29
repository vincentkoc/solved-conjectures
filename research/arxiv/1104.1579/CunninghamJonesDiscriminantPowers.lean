import Mathlib

/-! Remove the auxiliary radius and factorial from the determinant estimate. -/
namespace CunninghamChain.JonesDiscriminant

theorem power_certificate {T j k d v : ℕ} {R : ℝ} (nn : 0 ≤ R)
    (lower : 2^T ≤ v) (rad : R^j ≤ (2:ℝ)^T)
    (bound : (v:ℝ)^k ≤ 2^((k+1)*d)*4^(k*k)*((d+k).factorial:ℝ)*R^((d+k)*d)) :
    j*k*T ≤ j*k*d + j*(d+2*k^2+(d+k)*(Nat.log 2 (d+k)+1)) + T*(d+k)*d := by
  let N := d+k
  let L := Nat.log 2 N+1
  let B := (k+1)*d+2*(k*k)+N*L
  have fl : N.factorial ≤ 2^(N*L) := by
    calc
      _ ≤ N^N := N.factorial_le_pow
      _ ≤ (2^L)^N := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) N).le _
      _ = _ := by rw [←pow_mul,mul_comm]
  have h1 : (2:ℝ)^(T*k) ≤ (2:ℝ)^B*R^(N*d) := by
    calc
      _ = ((2:ℝ)^T)^k := pow_mul ..
      _ ≤ (v:ℝ)^k := pow_le_pow_left₀ (by positivity) (by exact_mod_cast lower) _
      _ ≤ _ := bound
      _ ≤ 2^((k+1)*d)*4^(k*k)*((2:ℝ)^(N*L))*R^(N*d) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg nn _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast fl
      _ = _ := by
        dsimp only [B]
        rw [pow_add,pow_add,pow_mul 2 2,show (2:ℝ)^2=4 by norm_num]
  have h2 : (2:ℝ)^(T*k*j) ≤ (2:ℝ)^(B*j+T*(N*d)) := by
    calc
      _ = ((2:ℝ)^(T*k))^j := pow_mul ..
      _ ≤ ((2:ℝ)^B*R^(N*d))^j := pow_le_pow_left₀ (by positivity) h1 _
      _ = (2:ℝ)^(B*j)*(R^j)^(N*d) := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (N*d)]
      _ ≤ (2:ℝ)^(B*j)*((2:ℝ)^T)^(N*d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (pow_nonneg nn _) rad _
      _ = _ := by rw [←pow_mul,←pow_add]
  have g := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h2
  dsimp [B,N,L] at g
  nlinarith only [g]

#print axioms power_certificate
end CunninghamChain.JonesDiscriminant
