import Green51UniformOmissionAllowance

/-! # Uniform logarithmic error for a prescribed set of omitted directions -/

open scoped Pointwise

open Real
namespace Green51BalancedOmissions

theorem lower_log_loss {N k r c D : ℝ} (np : 0<N) (kp : 1≤k) (rp : 0≤r) (cp : 0≤c)
    (half : N/2≤D) (loss : N-D ≤ (c+r+1)*k) :
    r*k*(k-1)/(2*D)-r*k*(k-1)/(2*N) ≤ r*(c+r+1)*k^3/N^2 := by
  have dp : 0<D := by linarith
  have a : r*k*(k-1) ≤ r*k^2 := by nlinarith only [mul_nonneg rp (by linarith only [kp] : 0≤k)]
  have dprod : N^2 ≤ 2*D*N := by nlinarith only [mul_le_mul_of_nonneg_right half np.le]
  have lo : 0 ≤ r*k*(k-1) := by positivity
  calc _ = (r*k*(k-1)*(N-D))/(2*D*N) := by field_simp [dp.ne',np.ne'] <;> ring
       _ ≤ (r*k*(k-1)*((c+r+1)*k))/(2*D*N) := by gcongr
       _ ≤ (r*k^2*((c+r+1)*k))/N^2 := by gcongr
       _ = _ := by ring

theorem accumulated_overlap {N a k r c D : ℝ} (np : 0<N) (kp : 0≤k) (rp : 0≤r) (cp : 0≤c)
    (ar : a≤N) (half : N/2≤D) (missing : N-a≤c*k) :
    k*collision_allowance N a r k D ≤ (4*r*c+8*r^2)*k^3/N^2 := by
  have dp : 0<D := by linarith
  have mq : 0 ≤ N-a := sub_nonneg.mpr ar
  have poor : k*(r*(N-a)*k/D^2+r^2*N*k^2/D^3) ≤
      k*(r*(c*k)*k/(N/2)^2+r^2*N*k^2/(N/2)^3) := by gcongr
  apply poor.trans
  apply le_of_eq
  field_simp [np.ne'] <;> ring

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.lower_log_loss
#print axioms Green51BalancedOmissions.accumulated_overlap
