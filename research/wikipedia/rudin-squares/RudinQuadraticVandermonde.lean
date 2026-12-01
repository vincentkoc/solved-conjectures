import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic

/-! Divisibility of the determinant for many roots of one monic quadratic in an interval. -/

set_option pp.fullNames true

open Finset Polynomial

namespace RudinsConjecture.Agreement

/-- The even and odd monic columns have leading degrees 0,1,2,... . -/
theorem quadratic_vandermonde {n : ℕ} (x : Fin n → ℤ) (P : ℤ[X]) (m : ℤ)
    (hmon : P.Monic) (hdeg : P.natDegree = 2) (h : ∀ i, m ∣ P.eval (x i)) :
    m ^ (∑ j : Fin n, (j:ℕ)/2) ∣ (Matrix.vandermonde x).det := by
  classical
  let f (j : Fin n) := X ^ ((j:ℕ)%2) * P ^ ((j:ℕ)/2)
  have mon (j : Fin n) : (f j).Monic := (monic_X.pow _).mul (hmon.pow _)
  have deg (j : Fin n) : (f j).natDegree = (j:ℕ) := by
    dsimp only [f]
    rw [natDegree_mul (monic_X.pow _).ne_zero (hmon.pow _).ne_zero,
      natDegree_X_pow, natDegree_pow, hdeg]
    omega
  choose u hu using h
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    x i ^ ((j:ℕ)%2) * u i ^ ((j:ℕ)/2)
  use A.det
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x f deg mon, ← Finset.prod_pow_eq_pow_sum]
  rw [← Matrix.det_mul_row (fun j : Fin n => m ^ ((j:ℕ)/2)) A]
  congr 1
  ext i j
  simp only [Matrix.of_apply, f, eval_mul, eval_pow, eval_X, hu, mul_pow, A]
  ring

/-- Restricting the roots to one residue modulo a factor coprime to the other
factor leaves an ordinary monic quadratic congruence on the quotient coordinates. -/
theorem normalized_congruence (m d r : ℤ) (hcop : IsCoprime d m) :
    ∃ u : ℤ, ∀ y : ℤ, m ∣ (r+d*y)^2-r^2 → m ∣ y*(y+u) := by
  have cancel (z : ℤ) : m ∣ d*z → m ∣ z := hcop.symm.dvd_of_dvd_mul_left
  obtain ⟨s,t,h⟩ := hcop
  refine ⟨2*r*s, fun y hy => ?_⟩
  have h₁ : m ∣ d * (y*(2*r+d*y)) := by
    convert hy using 1
    ring
  obtain ⟨w,hw⟩ := cancel _ h₁
  use s*w+t*y^2
  linear_combination s*hw - y^2*h

private theorem halfColumns (h : ℕ) : (∑ j : Fin (2*h+1), (j:ℕ)/2) = h^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j/2)]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = (2*h+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h₁ : (2*h+1)/2 = h := by omega
    have h₂ : (2*h+1+1)/2 = h+1 := by omega
    rw [h₁,h₂]
    ring

private theorem pairCount (n : ℕ) :
    (∑ i : Fin n, (Ioi i).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.card_Ioi] at ih ⊢
    have e : (∑ i : Fin n, (n-((i:ℕ)+1))) = n.choose 2 := by
      convert ih using 1
      apply Finset.sum_congr rfl
      intro i _
      omega
    simp [e,Nat.choose_succ_succ,Nat.choose_one_right]

/-- The spacing estimate for 2h+1 roots of a monic quadratic. -/
theorem odd_spacing (h m W : ℕ) (x : Fin (2*h+1) → ℤ) (inj : Function.Injective x)
    (P : ℤ[X]) (hmon : P.Monic) (hdeg : P.natDegree=2) (hm : ∀ i, (m:ℤ) ∣ P.eval (x i))
    (hw : ∀ i j, (x j - x i).natAbs ≤ W) :
    m^(h^2) ≤ W^(h*(2*h+1)) := by
  have dv := quadratic_vandermonde x P (m:ℤ) hmon hdeg hm
  rw [halfColumns] at dv
  have hlo := Int.natAbs_le_of_dvd_ne_zero dv (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hlo
  apply le_trans hlo
  rw [Matrix.det_vandermonde]
  change Int.natAbsHom _ ≤ _
  simp only [map_prod]
  calc
    _ ≤ ∏ i : Fin (2*h+1), ∏ _j ∈ Ioi i, W := by
      apply Finset.prod_le_prod'
      intro i _
      exact Finset.prod_le_prod' (fun j _ => hw i j)
    _ = _ := by
      simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, pairCount, Nat.choose_two_right]
      congr 1
      exact Nat.div_eq_of_eq_mul_left (by decide) (by simp; ring)

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.quadratic_vandermonde
#print axioms RudinsConjecture.Agreement.normalized_congruence
#print axioms RudinsConjecture.Agreement.odd_spacing
