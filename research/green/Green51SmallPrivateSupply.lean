import Green51TwoCoordinateDeficit

/-! # Local private losses and the shared-coordinate supply -/

open Finset Green51CircuitMatching Green51SixBlocks Green51MatchingFrequency
namespace Green51MatchingDeficits
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem local_charge (P : Finset β) (Q : Edge → Finset β) (sub : ∀ e, Q e ⊆ P) :
    ∃ M : Finset Edge, IsMatching M ∧ 8 + 3 * (bits Q M).card ≤ 2 * P.card + 3 * M.card := by
  by_cases one : P.card ≤ 1
  · let M := factor 0
    have bound := card_le_card ((bits_subset Q M).trans (biUnion_subset.mpr (fun e _ => sub e)))
    exact ⟨M,(factor_eq 0).2, by have h : M.card = 3 := (factor_eq 0).1; omega⟩
  by_cases two : P.card = 2
  · obtain ⟨M,hm,loss⟩ := two_coordinate_loss P two Q sub
    exact ⟨M,hm,by omega⟩
  by_cases three : P.card ≤ 3
  · obtain ⟨M,hm,loss⟩ := private_deficit P Q three sub
    exact ⟨M,hm,by omega⟩
  · exact ⟨∅,by simp [IsMatching],by simpa [bits] using (show 8 ≤ 2 * P.card by omega)⟩

theorem private_supply (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 8 * Fintype.card ι ≤ 2 * Z.card + (shared Z Q).card := by
  classical
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  choose M hm h using fun b => local_charge (P b) (L b) (fun e => inter_subset_right)
  have total := sum_le_sum (s := univ) (fun b _ => h b)
  simp only [sum_add_distrib,← mul_sum, sum_const, card_univ, smul_eq_mul] at total
  have support := (grow (pack M) (pack_matching M hm)).trans (support_budget Z Q sub M)
  rw [card_pack] at support
  change ∑ b, (M b).card ≤ (shared Z Q).card + ∑ b, (bits (L b) (M b)).card at support
  have pool := partition_budget Z Q
  change (∑ b, (P b).card) + (shared Z Q).card ≤ Z.card at pool
  omega

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.local_charge
#print axioms Green51MatchingDeficits.private_supply
