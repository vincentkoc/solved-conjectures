import Green51AnchoredTrialSigns
import Green51InefficientSharedMarks
import Green51IndependentMatchingTrials

/-! # Total loss from the coordinates reached by private-free probes -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51PartialMatchings Green51MatchingParityExtremum Green51PrivateMatchingMixing Green51SharedMarkStability
open scoped BigOperators Classical
namespace Green51MatchingCycleProbes

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem hit_bound (Z : Finset β) (Q : ι → Edge → Finset β) (m : ι → Test) (ok : ∀ b,Sound (m b))
    (z : β) (hs : z∈shared Z Q) (eff : z∉inefficient Z Q) (hit : z∈out Q (fun b => focusSet (m b))) :
    trialProb Q (fun b => alternatives (m b)) z ≤ 5/6 := by
  let H (b : ι) := marked Q b z
  have special : Special H := by
    by_contra no
    exact eff (mem_filter.mpr ⟨hs,no⟩)
  have sig (b : ι) (M : Finset Edge) : sign (bits (Q b) M) z = sampleSign (H b) M := by
    change _ = sampleSign (edgeMarks (Q b) z) M
    simp [sign,sampleSign,sees_bit]
  have packed := packed_sign Q (fun b => focusSet (m b)) z
  rw [show sign (out Q (fun b => focusSet (m b))) z = -1 by simp [sign,hit]] at packed
  simp_rw [sig] at packed
  have floor := special_floor H m ok special packed.symm
  have avg := trial_product Q (fun b => alternatives (m b)) z
  simp_rw [sig] at avg
  change 1-2*trialProb Q (fun b => alternatives (m b)) z = ∏ b,meanSign (H b) (m b) at avg
  linarith

def trialGain (A : Edge → Finset β) (m : Test) : ℚ :=
  𝔼 j : Fin 6,(((alternatives m j).card:ℚ)-((bits A (alternatives m j)).card:ℚ))

theorem trial_charge (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (m : ι → Test) (ok : ∀ b,Sound (m b))
    (clear : ∀ b,bits (fun e => Q b e ∩ exclusive Z Q b) (focusSet (m b))=∅) :
    6*(∑ b,trialGain (fun e => Q b e ∩ exclusive Z Q b) (m b))+
      (∑ b,((focusSet (m b)).card:ℚ))≤6*((shared Z Q).card:ℚ)+((inefficient Z Q).card:ℚ) := by
  let E (b : ι) := focusSet (m b)
  let T := shared Z Q ∩ out Q E
  let R := T \ inefficient Z Q
  have first := (grow _ (pack_matching E (fun b => Green51MatchingCycleProbes.probe_matching (m b) (ok b)))).trans
    (shared_output_budget Z Q sub E)
  change (pack E).card ≤ T.card + ∑ b,(bits (fun e => Q b e ∩ exclusive Z Q b) (E b)).card at first
  simp only [card_pack,E,clear,card_empty,sum_const_zero,add_zero] at first
  have mass : (∑ b,((focusSet (m b)).card:ℚ))≤(T.card:ℚ) := by exact_mod_cast first
  have rem : (T.card:ℚ)≤(R.card:ℚ)+((inefficient Z Q).card:ℚ) := by
    have both := card_sdiff_add_card_inter T (inefficient Z Q)
    have le := card_le_card (show T ∩ inefficient Z Q⊆inefficient Z Q from inter_subset_right)
    exact_mod_cast (show T.card≤ R.card+(inefficient Z Q).card by dsimp only [R];omega)
  let V (b : ι) := alternatives (m b)
  have cap (z : β) (hz : z∈shared Z Q) :
      trialProb Q V z≤1-(if z∈R then (1:ℚ) else 0)/6 := by
    by_cases yes : z∈R
    · obtain ⟨mem,eff⟩ := mem_sdiff.mp yes
      rw [if_pos yes]
      linarith [hit_bound Z Q m ok z hz eff (mem_inter.mp mem).2]
    · simp only [if_neg yes,zero_div,sub_zero]
      exact (expect_le_expect (s:=univ) (fun (x : ι → Fin 6) _ => (show
        (if z∈out Q (fun b => V b (x b)) then (1:ℚ) else 0)≤1 from by split <;> norm_num))).trans_eq
        (Fintype.expect_const _)
  have subR : R⊆shared Z Q := sdiff_subset.trans inter_subset_left
  have upper := sum_le_sum (s:=shared Z Q) (fun z hz => cap z hz)
  simp only [sum_sub_distrib,←sum_div,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subR,
    sum_const,nsmul_eq_mul,mul_one] at upper
  have budget := trial_budget Z Q sub grow V (fun b j => anchored_matching _ (ok b) j)
  change (∑ b,trialGain (fun e => Q b e ∩ exclusive Z Q b) (m b))≤∑ z∈shared Z Q,trialProb Q V z at budget
  linarith

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.hit_bound
#print axioms Green51MatchingCycleProbes.trial_charge
