import CunninghamJonesAuxiliaryCertificate
import CunninghamJonesAffineDichotomy

/-! An upper bound for the product of Jones roots with the auxiliary weight. -/
namespace CunninghamChain.JonesAuxiliary
open Polynomial
open scoped Polynomial

theorem weighted_root {m j : ℕ} (hm : 14 ≤ m) {z : ℂ}
    (hz : ((jonesSumPolynomial m j).map (Int.castRingHom ℂ)).IsRoot z) :
    (‖z‖^(j+1))^12 * ‖(auxiliary.map (Int.castRingHom ℂ)).eval z‖
      ≤ 72 * (m:ℝ)^12 * ‖z‖^79 := by
  have H := (jones_root_distance (by omega : 2 ≤ m) hz).1.le
  let f := Int.castRingHom ℂ
  have e := congrArg (fun p : ℂ[X] => p.eval z) (jones_geometric_map f m j)
  change ((jonesSumPolynomial m j).map f).eval z=0 at hz
  have eq : 0=z^(j+1)+((m:ℂ)-1)*z-m := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,hz,mul_zero,f,
      Int.coe_castRingHom,Int.cast_natCast] using e
  have eq' : z^(j+1)=(m:ℂ)-((m:ℂ)-1)*z := by linear_combination -eq
  have hn : ‖z‖^(j+1) = ‖(m:ℂ)-((m:ℂ)-1)*z‖ := by rw [←norm_pow,eq']
  have hm' : (14:ℝ) ≤ m := by exact_mod_cast hm
  have cases := affine_norm_dichotomy (m:ℝ) (by linarith) z H
  rw [Complex.ofReal_natCast,←hn] at cases
  rcases cases with far | near
  · have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) far 12)
        (norm_nonneg ((auxiliary.map f).eval z))
    have id := congrArg norm (difference_identity z)
    rw [norm_mul,norm_pow] at id
    calc
      _ ≤ ((m:ℝ)*‖1-z‖)^12 * ‖(auxiliary.map f).eval z‖ := h
      _ = (m:ℝ)^12 * ‖∏ k ∈ Finset.range 12,(1-z^(k+1))‖ := by rw [mul_pow,mul_assoc,←id]
      _ ≤ _ := by
        have bound := mul_le_mul_of_nonneg_left (difference_norm z H) (show 0≤(m:ℝ)^12 by positivity)
        linarith only [bound]
  · have near' := pow_le_pow_left₀ (by positivity) near 6
    have h := mul_le_mul near' (auxiliary_norm z H) (norm_nonneg _) (by positivity)
    have c : (479001600:ℝ) ≤ 72*(m:ℝ)^6 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤14) hm' 6
      linarith only [this]
    have zle : ‖z‖^78 ≤ ‖z‖^79 := pow_le_pow_right₀ H (by decide)
    calc
      _ ≤ (m:ℝ)^6 * 479001600 * ‖z‖^78 := by
        calc
          _ = ((‖z‖^(j+1))^2)^6 * ‖(auxiliary.map f).eval z‖ := by ring
          _ ≤ _ := h
          _ = _ := by ring
      _ ≤ (m:ℝ)^6 * (72*(m:ℝ)^6) * ‖z‖^79 :=
        mul_le_mul (mul_le_mul_of_nonneg_left c (by positivity)) zle (by positivity) (by positivity)
      _ = _ := by ring

#print axioms weighted_root
end CunninghamChain.JonesAuxiliary
