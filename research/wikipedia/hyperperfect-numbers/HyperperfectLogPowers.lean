import HyperperfectLogarithmicPopulation

/-! # Logarithmic savings for the original non-perfect hyperperfect set -/

open Finset Filter Real
namespace HyperperfectNumber.Population

noncomputable def originalInputs (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n ↦ ∃ k ≥ 2, IsHyperperfect k n

theorem original_count : ∀ᶠ X : ℕ in atTop,
    let u := log (log X)
    ((originalInputs X).card:ℝ) ≤ 3*X*exp (-(u*log u)/1600) := by
  classical
  filter_upwards [uniform_logarithmic_decay] with X bound
  have sub : originalInputs X ⊆ population X := by
    intro n hn
    obtain ⟨size,k,_,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨size,k,h⟩
  exact (show ((originalInputs X).card:ℝ) ≤ (population X).card by exact_mod_cast card_le_card sub).trans bound

theorem all_log_powers (A : ℝ) : ∀ᶠ X : ℕ in atTop,
    ((population X).card:ℝ)*(log X)^A ≤ 3*X := by
  have t : Tendsto (fun X : ℕ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [uniform_logarithmic_decay,t.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp t).eventually_ge_atTop (1600*A),
    eventually_ge_atTop (2:ℕ)] with X bound ub growth two
  let u := log (log X)
  have xp : 0 < log X := log_pos (by exact_mod_cast (show 1<X by omega))
  have positive : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1).trans ub
  change 1600*A ≤ log u at growth
  change ((population X).card:ℝ) ≤ 3*X*exp (-(u*log u)/1600) at bound
  calc
    _ ≤ (3*X*exp (-(u*log u)/1600))*(log X)^A :=
      mul_le_mul_of_nonneg_right bound (rpow_nonneg xp.le _)
    _ = 3*X*exp (-(u*log u)/1600+u*A) := by
      rw [rpow_def_of_pos xp,mul_assoc,←exp_add]
    _ ≤ _ := by
      have e : -(u*log u)/1600+u*A ≤ 0 := by
        nlinarith only [mul_nonneg positive (sub_nonneg.mpr growth)]
      exact (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr e) (by positivity)).trans_eq (mul_one _)

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.original_count
#print axioms HyperperfectNumber.Population.all_log_powers
