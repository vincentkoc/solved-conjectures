import WieferichBaseVariance
import WieferichCompleteLifts

/-! Finite-interval concentration for the canonical base-dependent prime count. -/
namespace WieferichPrime.BaseDensity
open Finset

def number (S : Finset ℕ) (a : ℕ) : ℕ := (S.filter (IsWieferichPrimeBase a)).card

theorem positive_variance (A N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∑ a ∈ Ico (A+1) (A+1+N), ((number S a:ℝ) - mass S)^2) ≤
      N*mass S + 3*(classes S)^2 + 2*classes S := by
  convert! variance_bound (A+1) N S pr using 1
  apply sum_congr rfl
  intro a ha
  have nz : a ≠ 0 := by have := (mem_Ico.mp ha).1;omega
  rw [score,score_eq_canonical nz S pr]
  rfl

noncomputable def deviations (A N : ℕ) (S : Finset ℕ) (D : ℝ) : Finset ℕ := by
  classical
  exact (Ico (A+1) (A+1+N)).filter (fun a => D ≤ |(number S a:ℝ) - mass S|)

theorem finite_deviations (A N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    {D : ℝ} (hD : 0 ≤ D) :
    ((deviations A N S D).card : ℝ)*D^2 ≤
      N*mass S + 3*(classes S)^2 + 2*classes S := by
  classical
  calc _ = ∑ a ∈ deviations A N S D, D^2 := by simp
       _ ≤ ∑ a ∈ deviations A N S D, ((number S a:ℝ)-mass S)^2 := by
         apply sum_le_sum
         intro a ha
         have h := (mem_filter.mp ha).2
         simpa only [sq_abs] using pow_le_pow_left₀ hD h 2
       _ ≤ ∑ a ∈ Ico (A+1) (A+1+N), ((number S a:ℝ)-mass S)^2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
       _ ≤ _ := positive_variance A N S pr

#print axioms WieferichPrime.BaseDensity.positive_variance
#print axioms WieferichPrime.BaseDensity.finite_deviations
end WieferichPrime.BaseDensity
