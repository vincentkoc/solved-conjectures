import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! Positive coefficient majorants record the amplification of each
retention-level observable by a real extrapolation polynomial. -/
namespace Erdos478.ThinnedImages
open Finset Polynomial Polynomial.Chebyshev

def dominates (p q : ℝ[X]) : Prop := ∀ i,|p.coeff i|≤q.coeff i

theorem dominates_mul {p q r s : ℝ[X]} (hp : dominates p q) (hr : dominates r s) : dominates (p*r) (q*s) := by
  intro i
  rw [coeff_mul,coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hp z.1) (hr z.2) (abs_nonneg _) ((abs_nonneg _).trans (hp _))

theorem dominates_sub {p q r s : ℝ[X]} (hp : dominates p q) (hr : dominates r s) : dominates (p-r) (q+s) := by
  intro i
  rw [coeff_sub,coeff_add]
  exact (abs_sub _ _).trans (add_le_add (hp i) (hr i))

theorem dominates_C {x y : ℝ} (h : |x|≤y) : dominates (C x) (C y) := by
  intro i
  by_cases eq : i=0
  · simpa only [eq,coeff_C_zero] using h
  · simp [coeff_C,eq]

theorem dominates_two_X : dominates (2*X) (2*X) := by
  intro i
  rw [abs_of_nonneg]
  rw [show (2:ℝ[X])*X=monomial 1 (2:ℝ) by rw [←C_mul_X_pow_eq_monomial,pow_one];exact congrArg (·*X) (map_natCast (C : ℝ →+* ℝ[X]) 2).symm,coeff_monomial]
  split_ifs <;> norm_num

theorem dominates_pow {p q : ℝ[X]} (hp : dominates p q) (m : ℕ) : dominates (p^m) (q^m) := by
  induction m with
  | zero => simpa only [pow_zero,map_one] using dominates_C (x:=1) (y:=1) (by norm_num)
  | succ m ih => simpa only [pow_succ] using dominates_mul ih hp

theorem chebyshev_majorant (n : ℕ) : ∃ q : ℝ[X],dominates (U ℝ n) q ∧ q.eval 1≤3^n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨1,?_,by simp⟩
    simpa only [Nat.cast_zero,U_zero,map_one] using dominates_C (x:=1) (y:=1) (by norm_num)
  | one => exact ⟨2*X,by simpa only [Nat.cast_one,U_one] using dominates_two_X,by norm_num⟩
  | more n ih1 ih2 =>
    obtain ⟨a,da,ma⟩ := ih1
    obtain ⟨b,db,mb⟩ := ih2
    refine ⟨2*X*b+a,?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,U_add_two] using dominates_sub (dominates_mul dominates_two_X db) da
    · simp only [eval_add,eval_mul,eval_ofNat,eval_X,mul_one]
      rw [pow_succ] at mb
      rw [pow_succ,pow_succ]
      linarith [show 0≤(3:ℝ)^n by positivity]

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.dominates
#print axioms Erdos478.ThinnedImages.dominates_mul
#print axioms Erdos478.ThinnedImages.dominates_sub
#print axioms Erdos478.ThinnedImages.dominates_C
#print axioms Erdos478.ThinnedImages.dominates_two_X
#print axioms Erdos478.ThinnedImages.dominates_pow
#print axioms Erdos478.ThinnedImages.chebyshev_majorant
