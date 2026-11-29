import Green51SixPointRank

/-! # Charging each missing private coordinate -/

open Finset Green51CircuitMatching Green51SixBlocks
namespace Green51MatchingFrequency
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Unused coordinates can be discarded when counting private and shared ones together. -/
theorem partition_budget (Z : Finset β) (Q : ι → Edge → Finset β) :
    (∑ b, (exclusive Z Q b).card) + (shared Z Q).card ≤ Z.card := by
  classical
  let P := exclusive Z Q
  have pair : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint P := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨e, he⟩ := (mem_filter.mp hj).2.1
    exact (mem_filter.mp hi).2.2 j ne.symm e he
  have dis : Disjoint (univ.biUnion P) (shared Z Q) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨b, _, own⟩ := mem_biUnion.mp hz
    obtain ⟨i, j, ne, ⟨e, he⟩, ⟨f, hf⟩⟩ := (mem_filter.mp h).2
    by_cases ib : i=b
    · exact (mem_filter.mp own).2.2 j (ib ▸ ne.symm) f hf
    · exact (mem_filter.mp own).2.2 i ib e he
  have sub : univ.biUnion P ∪ shared Z Q ⊆ Z :=
    union_subset (biUnion_subset.mpr (fun b _ => filter_subset _ _)) (filter_subset _ _)
  have cap := card_le_card sub
  rwa [card_union_of_disjoint dis, card_biUnion pair] at cap

theorem private_charge (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 4 * Fintype.card ι ≤ Z.card + (shared Z Q).card := by
  classical
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have pick (b : ι) : ∃ M : Finset Edge, IsMatching M ∧
      4 + 2 * (bits (L b) M).card ≤ (P b).card + 2 * M.card := by
    by_cases two : (P b).card ≤ 2
    · let M := factor 0
      have ms : M.card=3 := (factor_eq 0).1
      have inside : bits (L b) M ⊆ P b :=
        (bits_subset _ _).trans (biUnion_subset.mpr (fun _ _ => inter_subset_right))
      have lim := card_le_card inside
      exact ⟨M, (factor_eq 0).2, by omega⟩
    by_cases three : (P b).card ≤ 3
    · obtain ⟨M, hm, loss⟩ := private_deficit (P b) (L b) three (fun _ => inter_subset_right)
      exact ⟨M, hm, by omega⟩
    · exact ⟨∅, by simp [IsMatching], by simpa [bits] using (show 4 ≤ (P b).card by omega)⟩
  choose M hm cost using pick
  have c := sum_le_sum (s := univ) (fun b _ => cost b)
  simp only [sum_add_distrib,← mul_sum, sum_const, card_univ, smul_eq_mul] at c
  have cap := (grow (pack M) (pack_matching M hm)).trans (support_budget Z Q sub M)
  rw [card_pack] at cap
  change ∑ b, (M b).card ≤ (shared Z Q).card + ∑ b, (bits (L b) (M b)).card at cap
  have pool := partition_budget Z Q
  change (∑ b, (P b).card) + (shared Z Q).card ≤ Z.card at pool
  omega

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.partition_budget
#print axioms Green51MatchingFrequency.private_charge
