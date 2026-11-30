import AlmostPerfectQuarterBound

/-! # Quarter-power bound for the original almost-perfect predicate -/

open Filter Finset
namespace AlmostPerfectNumbers.NegativeShift

open Classical in
/-- The original almost-perfect predicate, including its powers of two. -/
noncomputable def almostPerfectUpTo (X : ℕ) := (Icc 1 X).filter AlmostPerfect

open Classical in
/-- Candidates for the witness in the upstream existence question. -/
noncomputable def witnessesUpTo (X : ℕ) :=
  (Icc 1 X).filter fun n ↦ AlmostPerfect n ∧ ¬ ∃ k : ℕ, n = 2^k

theorem original_counts (ε : ℝ) (pos : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    ((witnessesUpTo ⌊x⌋₊).card : ℝ) ≤ (almostPerfectUpTo ⌊x⌋₊).card ∧
    ((almostPerfectUpTo ⌊x⌋₊).card : ℝ) ≤ x^(1/4+ε) := by
  classical
  filter_upwards [quarter_count_real ε pos] with x h
  have w : witnessesUpTo ⌊x⌋₊ ⊆ almostPerfectUpTo ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hi,ha,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,ha⟩
  have a : almostPerfectUpTo ⌊x⌋₊ ⊆ solutions ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hi,ha⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,original_in_class ha⟩
  exact ⟨by exact_mod_cast card_le_card w, (by exact_mod_cast card_le_card a :
    ((almostPerfectUpTo ⌊x⌋₊).card : ℝ) ≤ (solutions ⌊x⌋₊).card).trans h⟩

/-- The non-power witness is exactly the one quantified by the pinned question. -/
theorem original_type : (type_of% AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two) ↔
    ∃ n : ℕ, AlmostPerfect n ∧ ¬ ∃ k : ℕ, n = 2^k := Iff.rfl

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.original_counts
#print axioms AlmostPerfectNumbers.NegativeShift.original_type
