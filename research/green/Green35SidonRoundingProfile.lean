import Green35PolynomialSmoothing

/-! Local mass control for sampling a smoothed Green 35 profile. -/
namespace Green35SidonRounding
open Finset Polynomial Green35Polynomial Green35Window

/-- Mass of the input bins contributing to a single smoothed coefficient. -/
noncomputable def localMass {n : ℕ} (p : Fin n → ℝ) (k h : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val ≤ k ∧ k < i.val+h then p i else 0

theorem localMass_bound {n h : ℕ} {p : Fin n → ℝ} (hp : IsProfile p)
    (hh : 0<h) {M : ℝ} (cap : WindowCap p M) (k : ℕ) :
    (n:ℝ)*(localMass p k h)^2 ≤ 2*h*M := by
  let l : ℤ := 2*(k:ℤ)-2*h+1
  have rect : (localMass p k h)^2 ≤ windowMass p l (2*h-1) := by
    rw [pow_two,localMass,sum_mul_sum,windowMass]
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    by_cases hi : i.val ≤ k ∧ k < i.val+h
    · by_cases hj : j.val ≤ k ∧ k < j.val+h
      · have inside : l < (i.val:ℤ)+j.val ∧ (i.val:ℤ)+j.val≤l+(2*h-1:ℕ) := by
          dsimp [l];omega
        simp only [if_pos hi,if_pos hj,if_pos inside,le_rfl]
      · rw [if_neg hj,mul_zero];split <;> first | exact le_rfl | exact mul_nonneg (hp.1 i) (hp.1 j)
    · rw [if_neg hi,zero_mul];split <;> first | exact le_rfl | exact mul_nonneg (hp.1 i) (hp.1 j)
  have exactWidth : ((2*h-1:ℕ):ℝ)+1=2*h := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_two,Nat.cast_one];ring
  exact (mul_le_mul_of_nonneg_left rect (Nat.cast_nonneg n)).trans (by
    simpa only [exactWidth] using cap l (2*h-1))

theorem smooth_coeff_local {n : ℕ} (p : Fin n → ℝ) (k h : ℕ) :
    (smooth p h).coeff k = (h:ℝ)⁻¹*localMass p k h := by
  rw [smooth,coeff_C_mul]
  congr 1
  simp only [profilePoly,sum_mul,finsetSum_coeff,localMass,←C_mul_X_pow_eq_monomial,
    mul_assoc,coeff_C_mul,coeff_X_pow_mul',interval_coeff]
  apply sum_congr rfl;intro i _
  split_ifs <;> simp_all <;> omega

/-- The local point probability and the expected sum counts can be controlled
simultaneously before independent rounding. -/
theorem smooth_site_bound {n h : ℕ} {p : Fin n → ℝ} (hp : IsProfile p) (hh : 0<h)
    {M : ℝ} (cap : WindowCap p M) (k : ℕ) :
    (n:ℝ)*h*((smooth p h).coeff k)^2 ≤ 2*M := by
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  rw [smooth_coeff_local]
  calc (n:ℝ)*h*((h:ℝ)⁻¹*localMass p k h)^2 = (n*(localMass p k h)^2)/h := by field_simp
       _ ≤ _ := (div_le_iff₀ hr).mpr (by linarith only [localMass_bound hp hh cap k])

#print axioms localMass
#print axioms localMass_bound
#print axioms smooth_coeff_local
#print axioms smooth_site_bound
end Green35SidonRounding
