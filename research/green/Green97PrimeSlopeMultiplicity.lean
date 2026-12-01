import Green97DivisorPeriodCount

/-! Count affine slopes modulo a prime. -/

namespace Green97PrimeSlopeMultiplicity

open Green97CyclicTranslationCriterion Green97DivisorPeriodCount

theorem prime_slopes {p : ℕ} (hp : p.Prime) (h : 3 < p) : numberOfSlopes p = p-3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have ht : (2 : ZMod p) ≠ 0 := by
    simpa only [← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat] using hn
  have hpm : (1 : ZMod p) ≠ -1 := by intro he; apply ht; linear_combination he
  let bad : Finset (ZMod p) := {0, 1, -1}
  have size : bad.card = 3 := by simp [bad, hpm]
  have eqv : (Finset.univ.filter (GoodSlope p)) = Finset.univ \ bad := by
    ext x
    simp [GoodSlope, bad, isUnit_iff_ne_zero, ← sub_neg_eq_add, sub_ne_zero, not_or]
  rw [numberOfSlopes, Nat.card_eq_fintype_card, Fintype.card_subtype, eqv,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, size]

end Green97PrimeSlopeMultiplicity
