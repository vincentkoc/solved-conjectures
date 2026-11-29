import Erdos722LocalOverlapMoments

/-! Reversing the permutation exchanges the source and target in every overlap moment. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem map_back (g : Perm X) (A : Finset X) :
    (A.map g.toEmbedding).map g.symm.toEmbedding=A := by
  ext x
  simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem overlap_inverse (D T : Finset (Finset X)) (g : Perm X) :
    overlapScore D T g=overlapScore T D g.symm := by
  let F := D.filter fun A => A.map g.toEmbedding∈T
  let G := T.filter fun B => B.map g.symm.toEmbedding∈D
  have onto : F.image (fun A => A.map g.toEmbedding)=G := by
    ext B
    constructor
    · intro h
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      obtain ⟨src,hit⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hit,by simpa only [map_back] using src⟩
    · intro h
      obtain ⟨tar,hit⟩ := mem_filter.mp h
      have back : (B.map g.symm.toEmbedding).map g.toEmbedding=B := map_back g.symm B
      exact mem_image.mpr ⟨B.map g.symm.toEmbedding,mem_filter.mpr ⟨hit,by simpa only [back] using tar⟩,back⟩
  have eq := (card_image_of_injective F (map_injective g.toEmbedding)).symm.trans (congrArg Finset.card onto)
  simpa only [overlapScore,loadAt,blockHit,mem_filter,mem_univ,true_and,F,G] using eq

theorem overlap_moment_inverse {R : Type*} [AddCommMonoid R] (D T : Finset (Finset X)) (f : ℕ→R) :
    (∑ g : Perm X,f (overlapScore D T g))=∑ g : Perm X,f (overlapScore T D g) := by
  simp_rw [overlap_inverse D T]
  exact Equiv.sum_comp (Equiv.inv (Perm X)) (fun g => f (overlapScore T D g))

#print axioms overlap_inverse
#print axioms overlap_moment_inverse
end
end Erdos722.BlockRefinements
