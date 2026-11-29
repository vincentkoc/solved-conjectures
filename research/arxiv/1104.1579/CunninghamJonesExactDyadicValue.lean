import CunninghamJonesDyadicEvaluation

/-! The exact power of two dividing a Jones evaluation away from the diagonal. -/
namespace CunninghamChain.JonesDyadic
open Polynomial
open scoped Polynomial

theorem exact_evaluation {t j : ℕ} (ho : Odd t) (hne : j≠t) :
    ¬((2:ℤ)^(min t j+2)∣(jonesSumPolynomial (jonesConstant t) j).eval (-2)) := by
  intro h
  have hh := dvd_mul_of_dvd_right h (3:ℤ)
  rw [signed_evaluation ho] at hh
  have small (v : ℕ) : ¬(2^(v+2)∣2^(v+1) : Prop) := by
    intro dv
    have size := Nat.le_of_dvd (Nat.two_pow_pos (v+1)) dv
    rw [show v+2=v+1+1 by omega,pow_succ 2 (v+1)] at size
    have := Nat.two_pow_pos (v+1)
    omega
  rcases lt_or_gt_of_ne hne with hj | ht
  · rw [min_eq_right hj.le] at hh
    have high : (2:ℤ)^(j+2) ∣ 2^(t+1) := pow_dvd_pow _ (by omega)
    have low : (2:ℤ)^(j+2) ∣ (-2)^(j+1) := (dvd_sub_right high).mp hh
    have n := Int.natAbs_dvd_natAbs.mpr low
    simp only [Int.natAbs_pow,Int.natAbs_neg,show (2:ℤ).natAbs=2 by rfl] at n
    exact small j n
  · rw [min_eq_left ht.le] at hh
    have high : (2:ℤ)^(t+2) ∣ (-2)^(j+1) :=
      pow_dvd_pow_of_dvd_of_le (by norm_num : (2:ℤ) ∣ -2) (by omega)
    have low : (2:ℤ)^(t+2) ∣ 2^(t+1) := (dvd_sub_left high).mp hh
    have n := Int.natAbs_dvd_natAbs.mpr low
    simp only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl] at n
    exact small t n

theorem exact_factor_evaluation {t j : ℕ} (ht : 0<t) (ho : Odd t) (hne : j≠t)
    {A : ℤ[X]} (dv : A∣jonesSumPolynomial (jonesConstant t) j) (he : 2∣A.coeff 0) :
    (2:ℤ)^(min t j+1)∣A.eval (-2) ∧ ¬((2:ℤ)^(min t j+2)∣A.eval (-2)) := by
  refine ⟨factor_evaluation_dvd ht ho dv he,?_⟩
  obtain ⟨B,hB⟩ := dv
  intro h
  apply exact_evaluation ho hne
  rw [hB,eval_mul]
  exact dvd_mul_of_dvd_left h _

#print axioms exact_evaluation
#print axioms exact_factor_evaluation
end CunninghamChain.JonesDyadic
