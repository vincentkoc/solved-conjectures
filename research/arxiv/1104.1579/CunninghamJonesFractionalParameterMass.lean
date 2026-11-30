import CunninghamJonesParameterMass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A dyadically separated family has bounded fractional mass at its upper end. -/
namespace CunninghamChain.JonesOrderGrid
open Real Finset JonesParameterGap
open scoped Classical
noncomputable section

private theorem separated_mass (s : Finset ℕ) :
    ∀ T : ℕ, (∀ t∈s, t ≤ T ∧ exceptional t) →
      ∑ t∈s,(t:ℝ)^(5/7:ℝ) ≤ 4*(T:ℝ)^(5/7:ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => intro T _;simp;positivity
  | insert a s lt ih =>
    intro T all
    have ⟨hi,ea⟩ := all a (mem_insert_self ..)
    have inside (t : ℕ) (ht : t∈s) := (all t (mem_insert_of_mem ht)).2
    have estimate := ih (a/2) fun t ht => ⟨by have := exceptional_gap (inside t ht) ea (lt t ht);omega,inside t ht⟩
    have apart : a ∉ s := fun h => (lt a h).false
    have half : (↑(a/2:ℕ):ℝ) ≤ (a:ℝ)/2 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact_mod_cast Nat.div_mul_le_self a 2
    have noneg : (0:ℝ) ≤ 5/7 := by norm_num
    have eh := Real.rpow_le_rpow (Nat.cast_nonneg _) half noneg
    rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num)] at eh
    have gain : 4/3 ≤ (2:ℝ)^(5/7:ℝ) := by
      calc
        4/3 ≤ sqrt 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ)]
        _ = (2:ℝ)^(1/2:ℝ) := sqrt_eq_rpow _
        _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have small : (↑(a/2:ℕ):ℝ)^(5/7:ℝ) ≤ (3/4)*(a:ℝ)^(5/7:ℝ) := by
      apply eh.trans
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left gain (rpow_nonneg (Nat.cast_nonneg a) (5/7:ℝ))]
    have atop := rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hi : (a:ℝ) ≤ T) noneg
    rw [sum_insert apart]
    linarith

theorem fractional_mass (T : ℕ) :
    ∑ t∈active T,(t:ℝ)^(5/7:ℝ) ≤ 4*(T:ℝ)^(5/7:ℝ) :=
  separated_mass _ T fun _ ht =>
    ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1),(mem_filter.mp ht).2⟩

#print axioms fractional_mass
end
end CunninghamChain.JonesOrderGrid
