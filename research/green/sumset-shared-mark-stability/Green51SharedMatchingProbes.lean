import Green51MarkedTrialOccupancy

/-! # Independent probes on all blocks with three private star coordinates -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51PartialMatchings Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem probe_balance (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q) :
    3*(Fintype.card ι:ℚ)+7/6*(∑ b,goodWeight (exclusive Z Q b) (fun e => Q b e ∩ exclusive Z Q b)) ≤
      (Z.card:ℚ)+((inefficient Z Q).card:ℚ)/6 := by
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  choose m hm using fun b => choose_mode (P b) (L b)
  let G : ℚ := ∑ b,goodWeight (P b) (L b)
  let V (b : ι) := pick (m b)
  let E (b : ι) := probe (m b)
  let T := shared Z Q ∩ out Q E
  let R := T \ inefficient Z Q
  have reduced (b : ι) : bits (L b) (E b)=∅ :=
    probe_clear (P b) (L b) (fun _ => inter_subset_right) (hm b)
  have first := (grow _ (pack_matching E (fun b => probe_matching (m b)))).trans
    (shared_output_budget Z Q sub E)
  change (pack E).card ≤ T.card + ∑ b,(bits (L b) (E b)).card at first
  simp only [card_pack,reduced,card_empty,sum_const_zero,add_zero] at first
  have Gbound : G≤(T.card:ℚ) := by
    have cast : (∑ b,((E b).card:ℚ))≤(T.card:ℚ) := by exact_mod_cast first
    simpa only [E,fun b => probe_card (hm b)] using cast
  have count : (T.card:ℚ) ≤ (R.card:ℚ)+((inefficient Z Q).card:ℚ) := by
    have s := card_sdiff_add_card_inter T (inefficient Z Q)
    have h := card_le_card (show T ∩ inefficient Z Q ⊆ inefficient Z Q from inter_subset_right)
    exact_mod_cast (show T.card≤ R.card+(inefficient Z Q).card by dsimp only [R];omega)
  have point (z : β) (hz : z∈shared Z Q) : trialProb Q V z ≤ 1-(if z∈R then (1:ℚ) else 0)/6 := by
    by_cases yes : z∈R
    · obtain ⟨mem,eff⟩ := mem_sdiff.mp yes
      have touch : z∈out Q E := (mem_inter.mp mem).2
      rw [if_pos yes]
      linarith [prob_probe_cap Z Q m z hz eff touch]
    · simpa only [if_neg yes,zero_div,sub_zero,V] using prob_at_most_one Q m z
  have subR : R⊆shared Z Q := (sdiff_subset).trans inter_subset_left
  have cap := sum_le_sum (s:=shared Z Q) (fun z hz => point z hz)
  simp only [sum_sub_distrib,←sum_div,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subR,
    sum_const,nsmul_eq_mul,mul_one] at cap
  have budget := trial_budget Z Q sub grow V (fun b k => picked_matching (m b) k)
  have each := sum_le_sum (s:=univ) (fun b _ => expected_gain (P b) (L b) (fun _ => inter_subset_right) (hm b))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at each
  change (Fintype.card ι:ℚ)*3 - (∑ b,((P b).card:ℚ)) + G ≤
    ∑ b,𝔼 k : Fin 6,(((V b k).card:ℚ)-((bits (L b) (V b k)).card:ℚ)) at each
  change (∑ b,𝔼 k : Fin 6,(((V b k).card:ℚ)-((bits (L b) (V b k)).card:ℚ))) ≤ ∑ z∈shared Z Q,trialProb Q V z at budget
  have pool := Green51MatchingFrequency.partition_budget Z Q
  have room : (∑ b,((P b).card:ℚ))+((shared Z Q).card:ℚ)≤(Z.card:ℚ) := by exact_mod_cast pool
  change 3*(Fintype.card ι:ℚ)+7/6*G ≤ _
  linarith

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.probe_balance
