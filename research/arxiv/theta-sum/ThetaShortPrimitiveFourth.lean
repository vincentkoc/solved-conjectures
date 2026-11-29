import ThetaHarmonicProductGrid
import ThetaShortPrimitiveKernel
import ThetaConductorHarmonicTail

/-! Fourth moment of a short polynomial from its integer product diagonal and the primitive kernel. -/
namespace Arxiv.«2501.03234».ThetaShortPrimitiveFourth
open Finset Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaHarmonicCollisions
open ThetaCharacterPolynomialEnergy ThetaHarmonicProductGrid ThetaConductorHarmonicTail
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ q

omit [NeZero q] in
theorem product_expansion (χ : Char) {N : ℕ} (hN : 0 < N) :
    shortSum N χ^2=∑ u∈grid N,(w u:ℂ)*χ (label u:ZMod q) := by
  have e : shortSum N χ=∑ n∈Ico 1 N,χ (n:ZMod q)/(n:ℂ) := by
    unfold shortSum;rw [←sum_range_add_sum_Ico _ hN];simp
  rw [e,pow_two]
  simp [grid,sum_product,w,label,coeff,Nat.cast_mul,map_mul,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring

theorem bound (N : ℕ) (hN : 0 < N) :
    ∑ χ∈good q,‖shortSum N χ‖^4≤(good q).card*diagonal N+
      (2*q.divisors.card*(N:ℝ)^2)*(harmonic N:ℝ)^4 := by
  let G := grid N
  let K := 2*(q.divisors.card:ℝ)*(N:ℝ)^2
  have hK : 0≤K := by dsimp [K];positivity
  have hm (χ : Char) : ‖shortSum N χ‖^4=‖∑ u∈G,(w u:ℂ)*χ (label u:ZMod q)‖^2 := by
    rw [←product_expansion χ hN,norm_pow];ring
  simp_rw [hm]
  rw [identity (good q) G label w]
  have cell (i : ℕ×ℕ) (hi : i∈G) (j : ℕ×ℕ) (hj : j∈G) :
      (w i*w j)*(corr (good q) (label i) (label j)).re≤
        (good q).card*(if label i=label j then w i*w j else 0)+K*(w i*w j) := by
    have hw : 0≤w i*w j := by unfold w coeff;positivity
    by_cases e : label i=label j
    · rw [if_pos e,e]
      exact (mul_le_mul_of_nonneg_left (ThetaShortPrimitiveKernel.diagonal (good q) (label j)) hw).trans
        (by rw [mul_comm (w i*w j)];exact le_add_of_nonneg_right (mul_nonneg hK hw))
    · rw [if_neg e,mul_zero,zero_add,mul_comm K]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (Complex.re_le_norm _).trans ((ThetaShortPrimitiveKernel.off_diagonal e (ThetaHarmonicProductGrid.pos hj)).trans _)
      have small (v : ℕ×ℕ) (hv : v∈G) : label v≤N^2 :=
        (Nat.mul_le_mul (mem_Ico.mp (mem_product.mp hv).1).2.le (mem_Ico.mp (mem_product.mp hv).2).2.le).trans_eq (pow_two N).symm
      have e : ((label i:ℝ)+label j)≤2*(N:ℝ)^2 := by
        exact_mod_cast (show label i+label j≤2*N^2 by linarith only [small i hi,small j hj])
      exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans_eq (by dsimp [K];ring)
  have H := sum_le_sum (fun i hi => sum_le_sum (fun j hj => cell i hi j hj))
  simp only [sum_add_distrib,←mul_sum] at H
  rw [←sum_mul,←sq] at H
  have wh : 0≤∑ i∈G,w i := sum_nonneg (fun i _ => by unfold w coeff;positivity)
  have pw := pow_le_pow_left₀ wh (ThetaHarmonicProductGrid.total N) 2
  change _ ≤ (good q).card*diagonal N+K*(harmonic N:ℝ)^4
  have hp : (∑ i∈G,w i)^2≤(harmonic N:ℝ)^4 := pw.trans_eq (by ring)
  exact H.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp hK))

#print axioms product_expansion
#print axioms bound
end
end Arxiv.«2501.03234».ThetaShortPrimitiveFourth
