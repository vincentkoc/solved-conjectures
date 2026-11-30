import Green51SharedMatchingProbes

/-! # Balancing private costs with the number of three-star blocks -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51PartialMatchings Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem marked_stability_of_four (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (four : ∀ (P : Finset β) (A : Edge → Finset β),P.card=4 → (∀ e,A e⊆P) →
      (∀ M,IsMatching M → M.card≤(bits A M).card) → 44/245 ≤ ∑ z∈P,penalty (edgeMarks A z)) :
    894*Fintype.card ι + 3*(inefficient Z Q).card ≤ 268*Z.card := by
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have fixCost (b : ι) : (∑ z∈P b,penalty (edgeMarks (L b) z))=privateCost Z Q b := by
    apply sum_congr rfl
    intro z hz
    congr 1
    ext e
    simp [edgeMarks,marked,L,hz]
  choose v ok per using fun b => selected_block_bound (P b) (L b) (fun _ => inter_subset_right)
    (fun card expand => four _ _ card (fun _ => inter_subset_right) expand)
  have picked := sum_le_sum (s:=univ) (fun b _ => per b)
  simp only [fixCost,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,←sum_div] at picked
  have charge := mixed_budget Z Q sub grow v ok
  change (∑ b,gain (L b) (v b))+(∑ b,active (v b))/2 ≤ ((shared Z Q).card:ℚ) at charge
  have alternate := probe_balance Z Q sub grow
  change 3*(Fintype.card ι:ℚ)+7/6*(∑ b,goodWeight (P b) (L b))≤(Z.card:ℚ)+((inefficient Z Q).card:ℚ)/6 at alternate
  have pool := partition_budget Z Q
  have room : (∑ b,((P b).card:ℚ))+((shared Z Q).card:ℚ) ≤ (Z.card:ℚ) := by exact_mod_cast pool
  exact_mod_cast (show 894*(Fintype.card ι:ℚ)+3*((inefficient Z Q).card:ℚ) ≤ 268*(Z.card:ℚ) by linarith [scaled_balance Z Q sub grow])

theorem marked_support_of_four (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (four : ∀ (P : Finset β) (A : Edge → Finset β),P.card=4 → (∀ e,A e⊆P) →
      (∀ M,IsMatching M → M.card≤(bits A M).card) → 44/245 ≤ ∑ z∈P,penalty (edgeMarks A z)) :
    447*Fintype.card ι ≤ 134*Z.card := by
  have bound := marked_stability_of_four Z Q sub grow four
  omega

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.marked_stability_of_four
#print axioms Green51SharedMarkStability.marked_support_of_four
