import Green51AnchoredBlockChoice
import Green51MatchingMarkTradeoff

/-! # Joint support bound from fixed, cyclic and triple matching trials -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51PartialMatchings Green51MatchingParityExtremum Green51PrivateMatchingMixing Green51SharedMarkStability
open scoped BigOperators Classical
namespace Green51MatchingCycleProbes

theorem support_of_four {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q)
    (four : ∀ (P : Finset β) (A : Edge → Finset β),P.card=4 → (∀ e,A e⊆P) →
      (∀ M,IsMatching M → M.card≤(bits A M).card) → 8/49≤∑ z∈P,penalty (edgeMarks A z)) :
    177*Fintype.card ι ≤ 53*Z.card := by
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have fixCost (b : ι) : (∑ z∈P b,penalty (edgeMarks (L b) z))=privateCost Z Q b := by
    apply sum_congr rfl
    intro z hz
    congr 1
    ext e
    simp [edgeMarks,marked,L,hz]
  choose v m ok sound clear per using fun b => simultaneous_plan (P b) (L b) (fun _ => inter_subset_right)
    (fun card expand => four _ _ card (fun _ => inter_subset_right) expand)
  have picked := sum_le_sum (s:=univ) (fun b _ => per b)
  simp only [fixCost,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,←sum_div] at picked
  have mixed := mixed_budget Z Q sub grow v ok
  change (∑ b,gain (L b) (v b))+(∑ b,active (v b))/2 ≤ ((shared Z Q).card:ℚ) at mixed
  have alternate := trial_charge Z Q sub grow m sound clear
  change 6*(∑ b,trialGain (L b) (m b))+(∑ b,((focusSet (m b)).card:ℚ))
    ≤6*((shared Z Q).card:ℚ)+((inefficient Z Q).card:ℚ) at alternate
  have room : (∑ b,((P b).card:ℚ))+((shared Z Q).card:ℚ)≤(Z.card:ℚ) := by exact_mod_cast partition_budget Z Q
  exact_mod_cast (show 177*(Fintype.card ι:ℚ)≤53*(Z.card:ℚ) by linarith [scaled_balance Z Q sub grow])

theorem support_with_inefficiency {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q)
    (four : ∀ (P : Finset β) (A : Edge → Finset β),P.card=4 → (∀ e,A e⊆P) →
      (∀ M,IsMatching M → M.card≤(bits A M).card) → 44/245≤∑ z∈P,penalty (edgeMarks A z)) :
    177*Fintype.card ι ≤ 53*Z.card ∧ 53*(inefficient Z Q).card ≤
      18*Fintype.card ι+268*(53*Z.card-177*Fintype.card ι)/3 := by
  have cap := support_of_four Z Q sub grow (fun P A sz h ex => le_trans (by norm_num) (four P A sz h ex))
  have stability := marked_stability_of_four Z Q sub grow four
  exact ⟨cap,by omega⟩

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.support_of_four
#print axioms Green51MatchingCycleProbes.support_with_inefficiency
