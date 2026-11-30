import Green51ProductTypeFrequencies
import Green51FiniteTypeEntropy

/-! # Exact representation type counts for product subgroups -/

open scoped Pointwise

open Finset Green51ExactTilingMenus Green51NearTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise
variable (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K]
variable (m : Fin (Fintype.card H+1) → ℕ)

theorem type_iff_pattern (weight : (∑ j,m j*j.val)=Fintype.card K) (B : Finset (H × K)) :
    B∈typed_samples (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K)) ↔
      multiplicity (column_pattern H K B)=m := by
  have hp : (0:ℝ)<Fintype.card H := by exact_mod_cast Fintype.card_pos
  have kp : (0:ℝ)<Fintype.card K := by exact_mod_cast Fintype.card_pos
  have tile : (product_tile H K).card=Fintype.card H := by simp [product_tile]
  have eq (j : Fin (Fintype.card H+1)) :
      (counts B (product_tile H K) j:ℝ)=Fintype.card (H × K)*proportions m (Fintype.card K) j ↔
      multiplicity (column_pattern H K B) j=m j := by
    rw [pattern_count,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
    simp only [proportions,extended_counts,dif_pos j.isLt]
    have cancel (x : ℝ) : (Fintype.card H:ℝ)*Fintype.card K*(x/Fintype.card K)=Fintype.card H*x := by field_simp
    rw [cancel,mul_right_inj' hp.ne']
    exact Nat.cast_inj
  constructor
  · intro h;funext j
    exact (eq j).mp ((mem_typed.mp h).2 _ (mem_range.mpr (by rw [tile];exact j.isLt)))
  · intro h;apply mem_typed.mpr
    refine ⟨(pattern_card H K B).symm.trans (by rwa [h]),?_⟩
    intro j hj
    let i : Fin (Fintype.card H+1) := ⟨j,by simpa only [tile,mem_range] using hj⟩
    exact (eq i).mpr (congrFun h i)

theorem column_iff_pattern (B : Finset (H × K)) :
    column H K B∈column_families H K Fin.val m ↔ multiplicity (column_pattern H K B)=m := by
  constructor
  · intro mem
    obtain ⟨w,hw,hf⟩ := mem_biUnion.mp mem
    have eq : column_pattern H K B=w := funext (fun k => Fin.ext ((filling_mem H).mp hf k))
    rw [eq];exact (mem_filter.mp hw).2
  · intro eq
    exact mem_biUnion.mpr ⟨column_pattern H K B,by simpa [words] using eq,
      (filling_mem H).mpr (fun _ => rfl)⟩

theorem exact_product_count (total : (∑ j,m j)=Fintype.card K)
    (weight : (∑ j,m j*j.val)=Fintype.card K) :
    (typed_samples (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K))).card=
      Nat.multinomial univ m*∏ j,(Fintype.card H).choose j.val^m j := by
  have eq : (typed_samples (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K))).map
      (split_columns H K).toEmbedding=column_families H K Fin.val m := by
    ext c
    obtain ⟨B,rfl⟩ := (split_columns H K).surjective c
    rw [mem_map_equiv]
    rw [Equiv.symm_apply_apply]
    exact (type_iff_pattern H K m weight B).trans (column_iff_pattern H K m B).symm
  simpa only [card_map,family_count H Fin.val m Fin.val_injective,word_multinomial m total] using congrArg Finset.card eq

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.type_iff_pattern
#print axioms Green51OccupancyTypes.column_iff_pattern
#print axioms Green51OccupancyTypes.exact_product_count
