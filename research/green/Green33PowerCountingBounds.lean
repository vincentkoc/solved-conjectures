import Green33SignedPowerLimits

/-! # The counting lower bound for the normalized limits -/

namespace Green33PowerCountingBounds

open Filter Topology Finset Green33MultiplicityGraphLift Green33PowerPatch
  Green33PowerSeedTransfer Green33PowerBasisMinimum Green33SignedPowerLimits

variable {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]

/-- Counting all ordered seed pairs bounds the group order times the multiplicity. -/
theorem counting {d : Bool} {g : ℕ} {S : Finset H} (hS : Basis d g S) :
    g * Fintype.card H ≤ S.card ^ 2 := by
  have h := sum_le_sum (s := (univ : Finset H)) (fun h _ => hS h)
  have ht : (∑ h : H, (pairs d S S h).card) = S.card ^ 2 := by
    simp only [pairs]
    simpa [sq] using sum_card_fiberwise_eq_card_filter (S ×ˢ S) univ
      (fun p : H × H => p.1 + sign d p.2)
  rw [Nat.mul_comm g]
  simpa [ht] using h

theorem one_le_normalized (d : Bool) {g : ℕ} (hg : 0 < g) (hsize : g ≤ Fintype.card H) :
    1 ≤ normalized H d g := by
  obtain ⟨S,hS,hs⟩ := exists_minimum d hsize
  have hc := counting hS
  rw [hs] at hc
  have hh := Fintype.card_pos (α := H)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < (g:ℝ)*Fintype.card H))).mpr
  simp only [one_mul]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast hc⟩

/-- The limit is finite and at least one, in precisely the multiplicity
normalization used by Li and Yip. -/
theorem parity_limit_ge_one (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hG : 1 < Fintype.card G) (d : Bool) {g : ℕ} (hg : 0 < g) (r : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ Tendsto (fun n => normalized (Power G (2*n+r)) d g) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := parity_limit G hG d g r
  refine ⟨c,ge_of_tendsto hc ?_,hc⟩
  filter_upwards [eventually_ge_atTop g] with n hn
  apply one_le_normalized d hg
  simp only [Power,Fintype.card_fun,Fintype.card_fin]
  exact hn.trans ((by omega : n ≤ 2*n+r).trans (Nat.le_of_lt (Nat.lt_pow_self hG)))

#print axioms Green33PowerCountingBounds.counting
#print axioms Green33PowerCountingBounds.one_le_normalized
#print axioms Green33PowerCountingBounds.parity_limit_ge_one

end Green33PowerCountingBounds
