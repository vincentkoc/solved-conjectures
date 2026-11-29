import Erdos722CenteredTargetVariance

/-! A partial target uses at most one full design's supply of local blocks. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem partial_target_size {D T : Finset (Finset X)} {t k : ℕ} (d : D.IsBlockDesign t k)
    (unique : uniqueThrough t T) (sizes : ∀ B∈T,B.card=k) (tk : t≤k) : T.card≤D.card := by
  classical
  have bound := core_shadow_capacity (b:=k) (i:=t) unique ∅ (univ : Finset X)
    (by simp) (by simp) (Equiv.refl _)
  have row : ((univ : Finset X).powersetCard k).filter (fun B => (∅∪B).map (Equiv.refl X).toEmbedding∈T)=T := by
    ext B
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,empty_union,Equiv.refl_toEmbedding,map_refl]
    exact ⟨And.right,fun h => ⟨sizes B h,h⟩⟩
  rw [row,card_univ,←design_size d] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.choose_pos tk)

#print axioms partial_target_size
end
end Erdos722.BlockRefinements
