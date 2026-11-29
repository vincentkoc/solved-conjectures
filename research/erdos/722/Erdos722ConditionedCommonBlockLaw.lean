import Erdos722ConditionedPairFibre
import Erdos722ForcedOverlapChanges

/-! The entire common-block intersection profile, conditional on one specified common block. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem common_rank_row (D T : Finset (Finset X)) (A B : Finset X) (i : ℕ) (g : Perm X)
    (im : A.map g.toEmbedding=B) :
    (neighbors (winners D T g) B i).card =
      ((neighbors D A i).filter (fun P => P.map g.toEmbedding∈neighbors T B i)).card := by
  let F := (neighbors D A i).filter fun P => P.map g.toEmbedding∈neighbors T B i
  have mapF : F.image (map g.toEmbedding) = neighbors (winners D T g) B i := by
    ext H
    constructor
    · intro mem
      obtain ⟨P,hP,rfl⟩ := mem_image.mp mem
      obtain ⟨hD,hT⟩ := mem_filter.mp hP
      obtain ⟨Pmem,_⟩ := mem_filter.mp hD
      obtain ⟨Tmem,rank⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ Pmem,Tmem⟩,rank⟩
    · intro mem
      obtain ⟨w,rank⟩ := mem_filter.mp mem
      obtain ⟨old,Tmem⟩ := mem_inter.mp w
      obtain ⟨P,hP,rfl⟩ := mem_image.mp old
      have hr : (P∩A).card=i := by rw [←card_map (f:=g.toEmbedding),map_inter,im];exact rank
      exact mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hr⟩,mem_filter.mpr ⟨Tmem,rank⟩⟩,rfl⟩
  rw [←mapF,card_image_of_injective _ (map_injective g.toEmbedding)]

theorem rank_double_count (D T : Finset (Finset X)) (A B : Finset X) (i : ℕ) :
    (∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card) =
      ∑ P∈neighbors D A i,∑ Q∈neighbors T B i,(pairFibre A B P Q).card := by
  classical
  calc
    _ = ∑ g∈imageFibre A B,∑ P∈neighbors D A i,∑ Q∈neighbors T B i, if P.map g.toEmbedding=Q then 1 else 0 := by
      apply sum_congr rfl
      intro g hg
      rw [common_rank_row D T A B i g (mem_filter.mp hg).2,card_filter]
      simp only [sum_ite_eq]
    _ = _ := by
      simp only [pairFibre,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      rw [sum_comm]

theorem conditioned_common_rank {D T : Finset (Finset X)} {A B : Finset X} {k : ℕ}
    (d : ∀ P∈D,P.card=k) (t : ∀ Q∈T,Q.card=k) (sb : B.card=k) (i : ℕ) :
    k.choose i*((Fintype.card X-k).choose (k-i))*
      (∑ g∈imageFibre A B,(neighbors (winners D T g) B i).card) =
      (neighbors D A i).card*(neighbors T B i).card*(imageFibre A B).card := by
  rw [rank_double_count]
  simp_rw [mul_sum]
  calc
    _ = ∑ _P∈neighbors D A i,∑ _Q∈neighbors T B i,(imageFibre A B).card := by
      apply sum_congr rfl
      intro P hp
      obtain ⟨pD,rankP⟩ := mem_filter.mp hp
      apply sum_congr rfl
      intro Q hq
      obtain ⟨qT,rankQ⟩ := mem_filter.mp hq
      exact conditional_sphere_mass sb (d P pD) (t Q qT) rankP rankQ
    _ = _ := by simp [mul_assoc]

#print axioms common_rank_row
#print axioms rank_double_count
#print axioms conditioned_common_rank
end
end Erdos722.PoissonOverlap
