import Green17PointwisePolynomialCertificates

/-! # Positive density and the contribution of nonzero directions -/

namespace Green17FiniteDensityTransfer

open Finset Filter Green17 Green17PointwisePolynomialCertificates

theorem finite {n D : ℕ} {A : Finset (Fin n → ZMod 3)} (h : Certified A D) (hn : D<n) :
    A.card*2^n ≤ numRestrictedAPs A*2^(D+1) := by
  have hh := global h
  have hp : 2^(D+1) ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) hn
  have hm := Nat.mul_le_mul_left A.card hp
  rw [pow_succ] at hm ⊢
  rw [add_mul] at hh
  nlinarith

theorem positive (D : ℕ) {α : ℝ} (hα : 0<α) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Fin n → ZMod 3), Certified A D →
      α*3^n ≤ (A.card:ℝ) → c*6^n ≤ (numRestrictedAPs A:ℝ) := by
  refine ⟨α/2^(D+1),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop D] with n hn
  intro A hA hm
  have h : (A.card:ℝ)*(2:ℝ)^n ≤ (numRestrictedAPs A:ℝ)*2^(D+1) := by
    exact_mod_cast finite hA hn
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    α*6^n = (α*3^n)*(2:ℝ)^n := by rw [mul_assoc,←mul_pow]; norm_num
    _ ≤ (A.card:ℝ)*2^n := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := h

end Green17FiniteDensityTransfer

#print axioms Green17FiniteDensityTransfer.finite
#print axioms Green17FiniteDensityTransfer.positive
