import Green51SharedCoordinateBudget
import Green51ExclusiveCoordinateBudget

/-! # A strict weight-expansion bound for six-point blocks -/

open Finset Green51CircuitMatching
namespace Green51SixBlocks
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem deficient_blocks (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : (univ.filter (fun b => (exclusive Z Q b).card ≤ 3)).card ≤ (shared Z Q).card := by
  classical
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have pick (b : ι) : ∃ M : Finset Edge, IsMatching M ∧
      (bits (L b) M).card + (if (P b).card ≤ 3 then 1 else 0) ≤ M.card := by
    by_cases h : (P b).card ≤ 3
    · obtain ⟨M, hm, loss⟩ := private_deficit (P b) (L b) h (fun _ => inter_subset_right)
      exact ⟨M, hm, by rw [if_pos h]; omega⟩
    · exact ⟨∅, by simp [IsMatching], by simp [bits, h]⟩
  choose M hm cost using pick
  have c := sum_le_sum (s := univ) (fun b _ => cost b)
  rw [sum_add_distrib, sum_boole] at c
  have h := (grow (pack M) (pack_matching M hm)).trans (support_budget Z Q sub M)
  rw [card_pack] at h
  change ∑ b, (M b).card ≤ (shared Z Q).card + ∑ b, (bits (L b) (M b)).card at h
  change (univ.filter (fun b => (P b).card ≤ 3)).card ≤ (shared Z Q).card
  rw [Nat.add_comm] at h
  exact Nat.le_of_add_le_add_left (c.trans h)

/-- Three coordinates per block cannot sustain binary Hamming expansion on all disjoint matchings. -/
theorem six_block_bound (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : Fintype.card ι ≤ 3601 * (Z.card - 3 * Fintype.card ι) := by
  classical
  let A := univ.filter fun b => (exclusive Z Q b).card ≤ 3
  have small := deficient_blocks Z Q sub grow
  have ⟨base, share⟩ := excess_controls_shared Z Q sub grow
  change A.card ≤ (shared Z Q).card at small
  have unit (b : ι) : 4 ≤ (exclusive Z Q b).card + (if b ∈ A then 4 else 0) := by
    by_cases h : b ∈ A
    · simp [h]
    · have big : ¬ (exclusive Z Q b).card ≤ 3 := by
        intro bad
        exact h (mem_filter.mpr ⟨mem_univ _, bad⟩)
      simp only [if_neg h, add_zero]
      omega
  have sum := sum_le_sum (s := univ) (fun b _ => unit b)
  rw [sum_add_distrib] at sum
  have ct : (∑ b : ι, if b ∈ A then 4 else 0) = A.card * 4 := by
    rw [← sum_filter]
    simp
  rw [ct] at sum
  simp only [sum_const, card_univ, smul_eq_mul] at sum
  have total := exclusive_budget Z Q
  omega

end Green51SixBlocks
#print axioms Green51SixBlocks.deficient_blocks
#print axioms Green51SixBlocks.six_block_bound
