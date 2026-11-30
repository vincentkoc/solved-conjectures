import Erdos722RegularAdjacencyCounts

/-! Finite labeling bound for each intersection size. The numerator gains a power
of the point count whenever two different source blocks intersect. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv CyclicPacking BlockRefinements
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def overlapNumerator (v k j : ℕ) :=
  if j=0 then v.choose k else v*(v-2).choose (k-2)

theorem overlap_class_bound (τ : Perm X) (free : ∀ x,τ x≠x) {k : ℕ} (two : 2≤k) (j : ℕ) :
    (overlapClass τ k j).card≤overlapNumerator (Fintype.card X) k j := by
  by_cases zero : j=0
  · rw [overlapNumerator,if_pos zero]
    exact (card_filter_le ..).trans_eq (by rw [card_powersetCard,card_univ])
  · rw [overlapNumerator,if_neg zero]
    exact overlap_class_positive_bound τ free two (Nat.pos_of_ne_zero zero)

theorem weighted_match_bound (τ : Perm X) (free : ∀ x,τ x≠x) {A B : Finset X} {k j : ℕ}
    (two : 2≤k) (sa : A.card=k) (sb : B.card=k) (overlap : (B∩A).card=j) :
    (Fintype.card X).choose k*(k.choose j*(Fintype.card X-k).choose (k-j))*
        (labelHits A B τ).card ≤ (Fintype.card X).factorial*overlapNumerator (Fintype.card X) k j := by
  have stage := Nat.mul_le_mul_left ((Fintype.card X).choose k) (sphere_label_bound τ sa sb overlap)
  have uniform (C : Finset X) (hc : C∈overlapClass τ k j) : C.card=k :=
    (mem_powersetCard.mp (mem_filter.mp hc).1).2
  rw [←Nat.mul_assoc,blockHit_count _ uniform sa,Fintype.card_perm] at stage
  exact stage.trans (Nat.mul_le_mul_left _ (overlap_class_bound τ free two j))

#print axioms overlap_class_bound
#print axioms weighted_match_bound
end
end Erdos722.HigherRegularPacking
