import Green51PrivateBiasBalance

/-! # Combining private matching losses with the exact parity deficit -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51SixBlocks Green51MatchingFrequency
open Green51PartialMatchings Green51MatchingDeficits
open scoped BigOperators Classical
namespace Green51MatchingParityExtremum

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem matching_balance (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q)
    (four : ∀ b, (exclusive Z Q b).card = 4 →
      (∀ M, IsMatching M → M.card ≤ (bits (fun e => Q b e ∩ exclusive Z Q b) M).card) →
      2/15 ≤ privateCost Z Q b) :
    26*(Fintype.card ι:ℚ) + 2/3 * (∑ b, privateCost Z Q b) ≤ 8*(Z.card:ℚ) := by
  classical
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have pos (b : ι) : 0 ≤ privateCost Z Q b :=
    sum_nonneg (fun z _ => penalty_nonneg _)
  have pick (b : ι) : ∃ M : Finset Edge, IsMatching M ∧
      5 + 2*((bits (L b) M).card:ℚ) ≤ ((P b).card:ℚ) + 2*(M.card:ℚ) + 15/2*privateCost Z Q b := by
    have fromNat (M : Finset Edge) (deficit : 5 + 2*(bits (L b) M).card ≤ (P b).card + 2*M.card) :
        5 + 2*((bits (L b) M).card:ℚ) ≤ ((P b).card:ℚ) + 2*(M.card:ℚ) + 15/2*privateCost Z Q b := by
      have rat : (5:ℚ) + 2*((bits (L b) M).card:ℚ) ≤ ((P b).card:ℚ) + 2*(M.card:ℚ) := by exact_mod_cast deficit
      linarith [pos b]
    by_cases small : (P b).card ≤ 1
    · have lim := card_le_card ((bits_subset (L b) (factor 0)).trans
          (biUnion_subset.mpr (fun _ _ => inter_subset_right)))
      exact ⟨factor 0,(factor_eq 0).2,fromNat _ (by have := (factor_eq 0).1; omega)⟩
    by_cases two : (P b).card=2
    · obtain ⟨M,hm,h⟩ := two_coordinate_loss (P b) two (L b) (fun _ => inter_subset_right)
      exact ⟨M,hm,fromNat M (by omega)⟩
    by_cases three : (P b).card ≤ 3
    · obtain ⟨M,hm,h⟩ := private_deficit (P b) (L b) three (fun _ => inter_subset_right)
      exact ⟨M,hm,fromNat M (by omega)⟩
    by_cases eq : (P b).card=4
    · by_cases allM : ∀ M, IsMatching M → M.card ≤ (bits (L b) M).card
      · have slack := four b eq allM
        refine ⟨∅,by simp [IsMatching],?_⟩
        simp only [bits,fold_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,eq,Nat.cast_ofNat]
        linarith
      · push_neg at allM
        obtain ⟨M,hm,h⟩ := allM
        exact ⟨M,hm,fromNat M (by omega)⟩
    · exact ⟨∅,by simp [IsMatching],fromNat _ (by simp [bits];omega)⟩
  choose M hm cost using pick
  have agg := sum_le_sum (s:=univ) fun b _ => cost b
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at agg
  have cap := (grow (pack M) (pack_matching M hm)).trans (support_budget Z Q sub M)
  rw [card_pack] at cap
  change (∑ b, (M b).card) ≤ (shared Z Q).card + ∑ b, (bits (L b) (M b)).card at cap
  have pool := partition_budget Z Q
  change (∑ b, (P b).card) + (shared Z Q).card ≤ Z.card at pool
  have cr : ∑ b, ((M b).card:ℚ) ≤ ((shared Z Q).card:ℚ) + ∑ b, ((bits (L b) (M b)).card:ℚ) := by exact_mod_cast cap
  have pr : (∑ b, ((P b).card:ℚ)) + ((shared Z Q).card:ℚ) ≤ (Z.card:ℚ) := by exact_mod_cast pool
  linarith [private_penalty_balance Z Q sub grow]

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.matching_balance
