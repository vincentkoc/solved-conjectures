import DescartesCofactorFiber
import DescartesSquareDivisorBudget

/-! A bound for the total number of prime choices at small cofactors. -/

set_option pp.fullNames true

open Finset Real
open scoped ArithmeticFunction.sigma
namespace DescartesNumber.SpoofDensity

theorem fiber_sum {e : ℕ} (he : e=1 ∨ e=2) (U X : ℕ) :
    (∑ u ∈ Icc 1 U, ((primeFiber e u X).card:ℝ)) ≤
      U*(4*log U/log 2)+ (2*U)*(1+log (2*U))^2 := by
  classical
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have lin : ∀ u ∈ Icc 1 U, ((σ 1 (u^e)).primeFactors.card:ℝ) ≤ 4*log U/log 2 := by
    intro u hu
    obtain ⟨p,b⟩ := mem_Icc.mp hu
    apply (le_div_iff₀ lp).mpr
    have h := sigma_prime_count (e:=e) (by omega : 0<u)
    have le := log_le_log (by exact_mod_cast (show 0<u by omega)) (by exact_mod_cast b : (u:ℝ)≤U)
    have nn := log_nonneg (by exact_mod_cast p : (1:ℝ)≤u)
    rcases he with rfl|rfl <;> norm_num at h ⊢ <;> linarith
  have dbl : (Icc 1 U).image (fun u => 2*u) ⊆ Icc 1 (2*U) := by
    rintro _ hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨p,b⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have divs : (∑ u ∈ Icc 1 U, (((2*u)^2).divisors.card:ℝ)) ≤ (2*U)*(1+log (2*U))^2 := by
    have b := sum_le_sum_of_subset_of_nonneg dbl (f:=fun v : ℕ => ((v^2).divisors.card:ℝ))
      (fun _ _ _ => Nat.cast_nonneg _)
    rw [sum_image (fun x _ y _ h => by change 2*x=2*y at h; omega)] at b
    exact b.trans (by simpa using square_divisor_budget (2*U))
  calc
    _ ≤ ∑ u ∈ Icc 1 U, (((σ 1 (u^e)).primeFactors.card:ℝ)+((2*u)^2).divisors.card) := by
      apply sum_le_sum; intro u hu
      exact_mod_cast cofactor_fiber he (by have := (mem_Icc.mp hu).1; omega : 0<u) X
    _ ≤ ∑ u ∈ Icc 1 U, (4*log U/log 2+((2*u)^2).divisors.card) := by
      apply sum_le_sum; intro u hu
      exact add_le_add (lin u hu) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      exact add_le_add le_rfl divs

#print axioms DescartesNumber.SpoofDensity.fiber_sum
end DescartesNumber.SpoofDensity
