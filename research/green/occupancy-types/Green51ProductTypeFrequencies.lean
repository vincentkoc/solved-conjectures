import Green51ColumnMultiplicityClasses
import Green51OccupancyTypeScores

/-! # Representation frequencies of product subgroup samples -/

open scoped Pointwise

open Finset Green51ExactTilingMenus Green51NearTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise

def extended_counts {d : ℕ} (m : Fin (d+1) → ℕ) (j : ℕ) : ℕ :=
  if h : j<d+1 then m ⟨j,h⟩ else 0

noncomputable def proportions {d : ℕ} (m : Fin (d+1) → ℕ) (b j : ℕ) : ℝ :=
  (extended_counts m j:ℝ)/b

variable (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
variable [AddGroup H] [AddGroup K]

theorem product_counts (B : Finset (H × K)) (j : ℕ) :
    counts B (product_tile H K) j=Fintype.card H*(univ.filter fun k => (column H K B k).card=j).card := by
  have eq : (univ.filter fun x : H × K => representation B (product_tile H K) x=j)=
      (univ : Finset H) ×ˢ (univ.filter fun k => (column H K B k).card=j) := by
    ext ⟨h,k⟩
    simp [column_representation]
  simp [counts,eq]

def column_pattern (B : Finset (H × K)) (k : K) : Fin (Fintype.card H+1) :=
  ⟨(column H K B k).card,Nat.lt_succ_of_le (card_le_univ _)⟩

theorem pattern_count (B : Finset (H × K)) (j : Fin (Fintype.card H+1)) :
    counts B (product_tile H K) j=Fintype.card H*multiplicity (column_pattern H K B) j := by
  rw [product_counts,multiplicity]
  congr 1
  apply congrArg Finset.card
  ext k
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem pattern_card (B : Finset (H × K)) :
    (∑ j:Fin (Fintype.card H+1),multiplicity (column_pattern H K B) j*j.val)=B.card := by
  convert (Finset.sum_fiberwise' (univ : Finset K) (column_pattern H K B) Fin.val).trans
    (cardinal_sum H K B) using 1
  simp [multiplicity]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.extended_counts
#print axioms Green51OccupancyTypes.proportions
#print axioms Green51OccupancyTypes.product_counts
#print axioms Green51OccupancyTypes.column_pattern
#print axioms Green51OccupancyTypes.pattern_count
#print axioms Green51OccupancyTypes.pattern_card
