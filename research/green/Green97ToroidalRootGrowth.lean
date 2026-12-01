import Green97ToroidalBoardCount

/-! Extract the integer lower estimate needed for translation counts from a positive root limit. -/

namespace Green97ToroidalRootGrowth

open Filter Green97
open scoped Topology

theorem integer_lower_of_root_limit {F : Filter ℕ} (hF : F ≤ atTop) (a : ℕ → ℕ) {r : ℝ}
    (hr : 0 < r) (ha : Tendsto (fun n : ℕ ↦ (a n : ℝ)^((1:ℝ)/n)/n) F (𝓝 r)) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in F, n^n ≤ c^n * a n := by
  obtain ⟨c, hc⟩ := exists_nat_gt (2/r)
  have hc0 : 0 < (c : ℝ) := (div_pos (by norm_num) hr).trans hc
  have hrc : 1/(c : ℝ) < r := (div_lt_iff₀ hc0).mpr (by
    have h := (div_lt_iff₀ hr).mp hc
    linarith [mul_comm (c : ℝ) r])
  refine ⟨c, by exact_mod_cast hc0, ?_⟩
  filter_upwards [ha.eventually_const_le hrc, hF (eventually_ge_atTop 1)] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha0 : 0 ≤ (a n : ℝ) := by positivity
  have he : (n : ℝ) ≤ c*(a n : ℝ)^((1:ℝ)/n) := by
    have ht := (le_div_iff₀ hn').mp h
    field_simp [hc0.ne'] at ht
    nlinarith
  have hp := pow_le_pow_left₀ hn'.le he n
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow ha0 (by omega)] at hp
  exact_mod_cast hp

/-- The cited Bowtell--Keevash input is passed with its pinned theorem type. -/
theorem bowtell_keevash_lower (h : type_of% @Green97.green_97.variants.bowtell_keevash) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in toroidalDegrees, n^n ≤ c^n * numToroidalQueens n :=
  integer_lower_of_root_limit (show toroidalDegrees ≤ atTop from inf_le_left)
    numToroidalQueens (Real.exp_pos _) h

end Green97ToroidalRootGrowth
