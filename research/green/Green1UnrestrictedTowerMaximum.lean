import Green1TowerSchurLanguage
import Green1ExactPackingCounts

/-! Exact maximum over all subsets, with the literal sum-free predicate of Green 1. -/

open Filter
open scoped Topology
open Green1DyadicTowerEncoding Green1WindowWords Green1DyadicBoundaryStates Green1TowerSchurLanguage
open Green1ExactPackingCounts

namespace Green1UnrestrictedTowerMaximum

theorem exact (n : ℕ) :
    (∀ S : Finset ℕ, S ⊆ tower n → IsSumFree (S : Set ℕ) → S.card ≤ number n) ∧
    ∃ S : Finset ℕ, S ⊆ tower n ∧ IsSumFree (S : Set ℕ) ∧ S.card=number n := by
  constructor
  · intro S hs hf
    obtain ⟨w,hl,rfl⟩ := represents hs
    rw [card_chosen,← hl]
    exact feasible_bound w ((sum_free_iff _).mp hf)
  · obtain ⟨w,hl,hw,hc⟩ := word_witness n
    exact ⟨chosen w,hl ▸ chosen_subset w,(sum_free_iff _).mpr hw,(card_chosen w).trans hc⟩

theorem density : Tendsto (fun n : ℕ => (number n : ℝ)/(tower n).card) atTop (𝓝 (5/12 : ℝ)) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun _ : ℕ => (5/12 : ℝ)) atTop (𝓝 (5/12 : ℝ)) := tendsto_const_nhds
  have hu : Tendsto (fun n : ℕ => (5/12 : ℝ)+(7/12)*(n:ℝ)⁻¹) atTop (𝓝 (5/12 : ℝ)) := by
    simpa only [mul_zero,add_zero] using hl.add (inv.const_mul (7/12))
  have pos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (by omega : 0<n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [pos] with n hn
    rw [card_tower,Nat.cast_mul,Nat.cast_ofNat]
    apply (le_div_iff₀ (by positivity)).mpr
    have h : 5*(n:ℝ) ≤ 4*(number n:ℝ) := by exact_mod_cast (rounding n).1
    linarith
  · filter_upwards [pos] with n hn
    rw [card_tower,Nat.cast_mul,Nat.cast_ofNat]
    apply (div_le_iff₀ (by positivity)).mpr
    have h : 4*(number n:ℝ) ≤ 5*(n:ℝ)+7 := by exact_mod_cast (rounding n).2
    field_simp [hn.ne']
    nlinarith

end Green1UnrestrictedTowerMaximum
