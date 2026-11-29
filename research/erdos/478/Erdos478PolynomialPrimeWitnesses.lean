import Erdos478PolynomialForecastBounds

/-! # Prime witnesses above every threshold in a positive-frequency event -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real GapSieve
open scoped Classical
noncomputable section

theorem frequently_of_lower_frequency {E : ℕ → Prop} {δ : ℝ} (positive : 0<δ)
    (many : ∀ᶠ X : ℕ in atTop, δ<fraction X E) : ∃ᶠ p : ℕ in atTop, p.Prime ∧ E p := by
  rw [frequently_atTop]
  intro B
  by_contra! none
  have decay : Tendsto (fun X : ℕ => (B:ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  obtain ⟨X,high,low⟩ := (many.and (decay.eventually_lt_const positive)).exists
  have sub : (Nat.primesLE X).filter E ⊆ range B := by
    intro p hp
    obtain ⟨mem,ok⟩ := mem_filter.mp hp
    exact mem_range.mpr (lt_of_not_ge (fun h => none p h (Nat.mem_primesLE.mp mem).2 ok))
  have size := card_le_card sub
  rw [card_range] at size
  unfold fraction at high
  rw [Nat.primesLE_card_eq_primeCounting] at high
  exact (low.trans high).not_ge (div_le_div_of_nonneg_right (by exact_mod_cast size) (Nat.cast_nonneg _))

theorem deficit_scale (T : ℕ) :
    ∀ᶠ J : ℕ in atTop, (T:ℝ)≤(1/9:ℝ)*J/log J := by
  have small := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ep : 0<1/(9*((T:ℝ)+1)) := by positivity
  filter_upwards [small.eventually_lt_const ep,eventually_ge_atTop 2] with J ratio large
  have pos : 1<(J:ℝ) := by exact_mod_cast (show 1<J by omega)
  have logp := log_pos pos
  change log (J:ℝ)/(J:ℝ)<1/(9*((T:ℝ)+1)) at ratio
  have h := (div_lt_div_iff₀ (zero_lt_one.trans pos) (by positivity)).mp ratio
  apply (le_div_iff₀ logp).mpr
  nlinarith only [h,logp]

#print axioms frequently_of_lower_frequency
#print axioms deficit_scale
end
end Erdos478.CollisionPatterns
