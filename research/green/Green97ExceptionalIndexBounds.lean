import Green97StabilizerInversion

/-! Uniform estimates for boards whose group of row translations has specified index. -/

namespace Green97ExceptionalIndexBounds

open Green97 Green97TranslationFibres Green97ToroidalBoardCount Green97RowTranslationSubgroup
open Green97TranslationFixedCount Green97DivisorPeriodCount Green97StabilizerInversion

open scoped Classical

theorem count_le_all_maps (n : ℕ) [NeZero n] : numToroidalQueens n ≤ n^n := by
  rw [← literal_count]
  have h := Nat.card_le_card_of_injective (Subtype.val (p := Board (A := ZMod n)))
    Subtype.val_injective
  simpa only [Nat.card_fun, Nat.card_zmod] using h

theorem slopes_le (m : ℕ) [NeZero m] : numberOfSlopes m ≤ m := by
  simpa only [numberOfSlopes, Nat.card_zmod] using
    Nat.card_le_card_of_injective (Subtype.val (p := Green97CyclicTranslationCriterion.GoodSlope m))
      Subtype.val_injective

theorem weight_le (n : ℕ) [NeZero n] (d : ℕ) (hd : d ∣ n) : weight n d ≤ n*n^d := by
  obtain ⟨m, rfl⟩ := hd
  have hp : 0 < d*m := NeZero.pos _
  have : NeZero d := ⟨by rintro rfl; simp at hp⟩
  have : NeZero m := ⟨by rintro rfl; simp at hp⟩
  rw [weight, Nat.mul_div_cancel_left _ (NeZero.pos d), mul_pow]
  exact Nat.mul_le_mul ((slopes_le m).trans (Nat.le_mul_of_pos_left _ (NeZero.pos d)))
    (Nat.mul_le_mul_right _ (count_le_all_maps d))

theorem exactIndex_le (n : ℕ) [NeZero n] (d : ℕ) (hd : d ∣ n) : exactIndex n d ≤ weight n d := by
  rw [← indexDividing_formula n d hd]
  unfold exactIndex indexDividing restrictedCount
  apply Finset.card_le_card
  intro σ hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨hs.1, hs.2.dvd⟩

theorem index_sum (n : ℕ) [NeZero n] :
    (∑ d ∈ n.divisors, exactIndex n d) = numToroidalQueens n := by
  rw [divisor_sum n n (NeZero.ne n)]
  unfold indexDividing restrictedCount numToroidalQueens
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_iff_left (by simpa only [Nat.card_zmod] using (rowGroup (columns n σ)).index_dvd_card)

/-- Count an arbitrary family of indices below a cutoff, including all composites. -/
theorem index_family_bound (n : ℕ) [NeZero n] (I : Finset ℕ) (u : ℕ)
    (hI : I ⊆ n.divisors) (hu : ∀ d ∈ I, d ≤ u) :
    (∑ d ∈ I, exactIndex n d) ≤ n^2 * n^u := by
  calc
    _ ≤ ∑ _d ∈ I, n*n^u := by
      apply Finset.sum_le_sum
      intro d hd
      have hdiv := (Nat.mem_divisors.mp (hI hd)).1
      exact ((exactIndex_le n d hdiv).trans (weight_le n d hdiv)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos n) (hu d hd)))
    _ ≤ n^2*n^u := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card hI).trans (Nat.card_divisors_le_self n))

end Green97ExceptionalIndexBounds
