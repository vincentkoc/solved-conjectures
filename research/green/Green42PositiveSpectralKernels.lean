import Mathlib

/-! An integrable nonnegative spectral weight gives positive semidefinite sampling matrices. -/

open Finset MeasureTheory Matrix
open scoped ComplexConjugate

namespace Green42PositiveSpectralKernels

theorem rank_two {ι : Type*} [Fintype ι] (a b c : ι → ℝ) (w : ℝ) :
    (∑ i, ∑ j, c i*(w*(a i*a j+b i*b j))*c j) =
      w*((∑ i,c i*a i)^2+(∑ i,c i*b i)^2) := by
  calc _ = ∑ i, ∑ j, w*((c i*a i)*(c j*a j)+(c i*b i)*(c j*b j)) := by
             apply sum_congr rfl
             intro i _
             apply sum_congr rfl
             intro j _
             ring
       _ = _ := by
         simp_rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul]
         ring

theorem from_integral {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (weight : ℝ → ℝ) (a b : ℝ → ι → ℝ) (pos : ∀ w, 0 ≤ weight w)
    (int : ∀ i j, Integrable (fun w => weight w*(a w i*a w j+b w i*b w j)))
    (pair : ∀ i j, A i j=∫ w,weight w*(a w i*a w j+b w i*b w j)) : A.PosSemidef := by
  classical
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [conjTranspose_apply,star_trivial]
    rw [pair,pair]
    simp only [mul_comm (a _ j) (a _ i),mul_comm (b _ j) (b _ i)]
  · intro c
    let term (i j : ι) (w : ℝ) := c i*(weight w*(a w i*a w j+b w i*b w j))*c j
    have ti (i j : ι) : Integrable (term i j) := ((int i j).const_mul (c i)).mul_const (c j)
    have ts (i : ι) : Integrable (fun w => ∑ j,term i j w) := integrable_finsetSum _ fun j _ => ti i j
    have it (i j : ι) : (∫ w,term i j w) = c i*(A i j)*c j := by
      simp only [term,integral_mul_const,integral_const_mul,← pair]
    have eq : (∫ w, ∑ i, ∑ j,term i j w) = ∑ i,∑ j,c i*A i j*c j := by
      rw [integral_finsetSum _ fun i _ => ts i]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum _ fun j _ => ti i j]
      exact sum_congr rfl fun j _ => it i j
    have hn : 0 ≤ ∫ w,∑ i,∑ j,term i j w := by
      apply integral_nonneg
      intro w
      change 0 ≤ ∑ i,∑ j,c i*(weight w*(a w i*a w j+b w i*b w j))*c j
      rw [rank_two]
      exact mul_nonneg (pos w) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [eq] at hn
    simpa only [star_trivial,dotProduct,mulVec,Finset.mul_sum,mul_assoc] using hn

end Green42PositiveSpectralKernels
