import Erdos478ShortProfileChebyshev

/-! A polynomial in the probability of missing a fiber extrapolates
support size from retention levels inside one sparse sample. -/
namespace Erdos478.ThinnedImages
open Polynomial Polynomial.Chebyshev

noncomputable def mesh (k : ℕ) : ℝ := 1-((k:ℝ)^2)⁻¹

noncomputable def cutoff (k m : ℕ) : ℝ[X] :=
  (C ((2*(k:ℝ)+1)⁻¹)*U ℝ (2*k:ℕ))^m

theorem mesh_mem {k : ℕ} (hk : 0<k) : 0≤mesh k ∧ mesh k≤1 := by
  have k1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have sq : 1≤(k:ℝ)^2 := by nlinarith
  unfold mesh
  constructor
  · exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr sq)
  · exact sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))

theorem cutoff_one (k m : ℕ) : (cutoff k m).eval 1=1 := by
  simp only [cutoff,eval_pow,eval_mul,eval_C,U_eval_one,Nat.cast_mul,Nat.cast_ofNat]
  push_cast
  rw [inv_mul_cancel₀ (by positivity),one_pow]

theorem cutoff_degree (k m : ℕ) : (cutoff k m).natDegree≤2*k*m := by
  unfold cutoff
  rw [natDegree_pow,Nat.mul_comm m]
  exact Nat.mul_le_mul_right m (by simpa only [natDegree_U_natCast] using natDegree_C_mul_le ((2*(k:ℝ)+1)⁻¹) (U ℝ (2*k:ℕ)))

theorem cutoff_small {k : ℕ} (pos : 0<k) (m : ℕ) {y : ℝ} (lo : 0≤y) (hi : y≤mesh k) :
    |(cutoff k m).eval y|≤(1/2:ℝ)^m := by
  have kp : 0<(k:ℝ) := by exact_mod_cast pos
  have y1 := hi.trans (mesh_mem pos).2
  have gap : 1≤(1-y)*(k:ℝ)^2 := by
    have h : ((k:ℝ)^2)⁻¹≤1-y := by unfold mesh at hi;linarith
    simpa only [inv_mul_cancel₀ (by positivity : (k:ℝ)^2≠0)] using mul_le_mul_of_nonneg_right h (sq_nonneg (k:ℝ))
  have gain : 1≤(1-y^2)*(k:ℝ)^2 := by
    have := mul_nonneg (mul_nonneg lo (sub_nonneg.mpr y1)) (sq_nonneg (k:ℝ))
    nlinarith
  have base := ProfileRecovery.chebyshev_weight_bound (2*k) (by linarith : -1≤y) y1
  have lim : ((U ℝ (2*k:ℕ)).eval y)^2≤(k:ℝ)^2 := by
    calc
      _ ≤ _*((1-y^2)*(k:ℝ)^2) := le_mul_of_one_le_right (sq_nonneg _) gain
      _ = (((U ℝ (2*k:ℕ)).eval y)^2*(1-y^2))*(k:ℝ)^2 := by ring
      _ ≤ 1*(k:ℝ)^2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
      _ = _ := one_mul _
  have ab : |(U ℝ (2*k:ℕ)).eval y|≤(k:ℝ) := by nlinarith [sq_abs ((U ℝ (2*k:ℕ)).eval y),abs_nonneg ((U ℝ (2*k:ℕ)).eval y)]
  simp only [cutoff,eval_pow,eval_mul,eval_C,abs_pow,abs_mul,abs_of_pos (by positivity : 0<(2*(k:ℝ)+1)⁻¹)]
  apply pow_le_pow_left₀ (by positivity)
  rw [←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

theorem suppress_occupied {k h : ℕ} (pos : 0<k) (m : ℕ) (used : 0<h) :
    |(cutoff k m).eval ((mesh k)^h)|≤(1/2:ℝ)^m := by
  obtain ⟨a,b⟩ := mesh_mem pos
  exact cutoff_small pos m (pow_nonneg a _) (by simpa only [pow_one] using pow_le_pow_of_le_one a b used)

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.mesh
#print axioms Erdos478.ThinnedImages.cutoff
#print axioms Erdos478.ThinnedImages.mesh_mem
#print axioms Erdos478.ThinnedImages.cutoff_one
#print axioms Erdos478.ThinnedImages.cutoff_degree
#print axioms Erdos478.ThinnedImages.cutoff_small
#print axioms Erdos478.ThinnedImages.suppress_occupied
