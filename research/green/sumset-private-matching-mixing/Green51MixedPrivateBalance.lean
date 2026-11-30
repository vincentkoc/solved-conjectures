import Green51PrivateBlockPlans
import Green51MixedMatchingBudget

/-! # The mixed matching bound and stability of private-coordinate counts -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingParityExtremum Green51PartialMatchings
open Green51MatchingDeficits
open scoped BigOperators
namespace Green51PrivateMatchingMixing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem mixed_balance_of_four (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (w t : ℚ) (hw : 0 ≤ w) (ht : 0 ≤ t) (limit : t ≤ 1/2)
    (four_bound : ∀ (P : Finset β) (A : Edge → Finset β), P.card=4 → (∀ e,A e⊆P) →
      (∀ M, IsMatching M → M.card≤(bits A M).card) → 1+t ≤ w*(∑ z∈P,penalty (edgeMarks A z))) :
    30*(Fintype.card ι:ℚ)+(49/6-w)*(∑ b,privateCost Z Q b)+
      t*(∑ b,exceptional (exclusive Z Q b).card) ≤ 9*(Z.card:ℚ) := by
  classical
  let P := exclusive Z Q
  let L (b : ι) (e : Edge) := Q b e ∩ P b
  have idcost (b : ι) : (∑ z∈P b,penalty (edgeMarks (L b) z))=privateCost Z Q b := by
    apply sum_congr rfl
    intro z hz
    congr 1
    ext e
    simp [edgeMarks,marked,L,hz]
  choose v ok localCost using fun b => block_plan_of_four (P b) (L b) (fun _ => inter_subset_right) w t hw ht limit
    (fun size expand => four_bound _ _ size (fun _ => inter_subset_right) expand)
  have picked := sum_le_sum (s:=univ) (fun b _ => localCost b)
  simp only [idcost,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,←sum_div] at picked
  have actual := mixed_budget Z Q sub grow v ok
  have pool := Green51MatchingFrequency.partition_budget Z Q
  have pr : (∑ b,((P b).card:ℚ))+((shared Z Q).card:ℚ) ≤ (Z.card:ℚ) := by exact_mod_cast pool
  change (∑ b,gain (L b) (v b)) + (∑ b,active (v b))/2 ≤ ((shared Z Q).card:ℚ) at actual
  change 30*(Fintype.card ι:ℚ)+(49/6-w)*(∑ b,privateCost Z Q b)+t*(∑ b,exceptional (P b).card) ≤ 9*(Z.card:ℚ)
  linarith [private_penalty_balance Z Q sub grow]

theorem mixed_balance (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (a : ℚ) (lo : 0≤ a) (hi : a≤2/3) :
    30*(Fintype.card ι:ℚ)+(2/3-a)*(∑ b,privateCost Z Q b)+
      (2/15)*a*(∑ b,exceptional (exclusive Z Q b).card) ≤ 9*(Z.card:ℚ) := by
  have bound := mixed_balance_of_four Z Q sub grow (15/2+a) ((2/15)*a) (by linarith) (by positivity) (by linarith)
    (fun P A size subA expand => by
      have h := mul_le_mul_of_nonneg_left (four_private_penalty P size A subA expand)
        (show (0:ℚ) ≤ 15/2+a by linarith)
      linarith)
  convert bound using 1 <;> ring

theorem support_bound (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) : 10*Fintype.card ι ≤ 3*Z.card := by
  have cost : 0≤∑ b,privateCost Z Q b :=
    sum_nonneg (fun b _ => sum_nonneg (fun _ _ => penalty_nonneg _))
  have h := mixed_balance Z Q sub grow 0 (by norm_num) (by norm_num)
  exact_mod_cast (show 10*(Fintype.card ι:ℚ)≤3*(Z.card:ℚ) by linarith)

theorem private_count_stability (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) : 1350*Fintype.card ι +
      4*(univ.filter (fun b => (exclusive Z Q b).card≠0 ∧ (exclusive Z Q b).card≠3)).card ≤ 405*Z.card := by
  classical
  have h := mixed_balance Z Q sub grow (2/3) (by norm_num) le_rfl
  have count : (∑ b,exceptional (exclusive Z Q b).card) =
      ((univ.filter (fun b => (exclusive Z Q b).card≠0 ∧ (exclusive Z Q b).card≠3)).card:ℚ) := by
    have point (b : ι) : exceptional (exclusive Z Q b).card =
        (if (exclusive Z Q b).card≠0 ∧ (exclusive Z Q b).card≠3 then (1:ℚ) else 0) := by
      by_cases h : (exclusive Z Q b).card=0 ∨ (exclusive Z Q b).card=3 <;>
        simp [exceptional,←not_or,h]
    simp_rw [point]
    rw [Finset.sum_boole]
  exact_mod_cast (show (1350:ℚ)*Fintype.card ι+4*((univ.filter (fun b => (exclusive Z Q b).card≠0 ∧
      (exclusive Z Q b).card≠3)).card:ℚ) ≤ 405*Z.card by linarith [count])

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.mixed_balance_of_four
#print axioms Green51PrivateMatchingMixing.mixed_balance
#print axioms Green51PrivateMatchingMixing.support_bound
#print axioms Green51PrivateMatchingMixing.private_count_stability
