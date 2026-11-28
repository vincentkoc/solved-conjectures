import Erdos478JointSpacingDensity

/-! # Transferring density one outside finitely many primes -/
namespace Erdos478.PrimeSpacing
open Finset Filter Topology
open scoped Classical
noncomputable section

theorem eventual_prime_fraction {P Q : ℕ → Prop}
    (dense : Tendsto (fun X => primeFraction X P) atTop (𝓝 1))
    (imp : ∀ᶠ p : ℕ in atTop, p.Prime → P p → Q p) :
    Tendsto (fun X => primeFraction X Q) atTop (𝓝 1) := by
  obtain ⟨N,step⟩ := eventually_atTop.mp imp
  have decay : Tendsto (fun X : ℕ => (N:ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using dense.sub decay) tendsto_const_nhds
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
    have cover : (Nat.primesLE X).filter P ⊆ (Nat.primesLE X).filter Q ∪ range N := by
      intro p hp
      obtain ⟨pm,ok⟩ := mem_filter.mp hp
      by_cases hi : N≤p
      · exact mem_union_left _ (mem_filter.mpr ⟨pm,step p hi (Nat.mem_primesLE.mp pm).2 ok⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    have bound := (card_le_card cover).trans (card_union_le ..)
    rw [Finset.card_range] at bound
    change primeFraction X P-(N:ℝ)/X.primeCounting≤primeFraction X Q
    rw [sub_le_iff_le_add,primeFraction,primeFraction,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (Nat.cast_nonneg _)
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
    rw [primeFraction,div_le_iff₀ (Nat.cast_pos.mpr hx),one_mul]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

#print axioms eventual_prime_fraction
end
end Erdos478.PrimeSpacing
