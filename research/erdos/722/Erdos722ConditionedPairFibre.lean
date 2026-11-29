import Erdos722ForcedBlockFibre
import Erdos722IntersectionConditionalHits

/-! Exact second-block probabilities given a prescribed image of the first block. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def pairFibre (A B P Q : Finset X) := (imageFibre A B).filter fun g => P.map g.toEmbedding=Q

theorem pair_fibre_uniform (A B P C Q : Finset X) (sz : C.card=Q.card)
    (rk : (C∩B).card=(Q∩B).card) : (pairFibre A B P C).card=(pairFibre A B P Q).card := by
  classical
  obtain ⟨u,fix,move⟩ := pair_over_fixed sz rk
  have equiv_mem (g : Perm X) : g∈pairFibre A B P C ↔ u*g∈pairFibre A B P Q := by
    have move_eq (H U V : Finset X) (ev : U.map u.toEmbedding=V) :
        H.map g.toEmbedding=U ↔ H.map (u*g).toEmbedding=V := by
      rw [show H.map (u*g).toEmbedding=(H.map g.toEmbedding).map u.toEmbedding by rw [map_map];rfl,←ev,map_inj]
    simp only [pairFibre,imageFibre,mem_filter,mem_univ,true_and]
    exact and_congr (move_eq A B B fix) (move_eq P C Q move)
  have onto : (pairFibre A B P C).image (u*·)=pairFibre A B P Q := by
    ext g
    constructor
    · rintro hg
      obtain ⟨h,inside,rfl⟩ := mem_image.mp hg
      exact (equiv_mem h).mp inside
    · intro hg
      have back : u*(u⁻¹*g)=g := by simp
      exact mem_image.mpr ⟨u⁻¹*g,(equiv_mem _).mpr (back.symm ▸ hg),back⟩
  rw [←onto,card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]

theorem conditional_sphere_mass {A B P Q : Finset X} {k i : ℕ} (sb : B.card=k)
    (sp : P.card=k) (sq : Q.card=k) (src : (P∩A).card=i) (dst : (Q∩B).card=i) :
    k.choose i*((Fintype.card X-k).choose (k-i))*(pairFibre A B P Q).card=(imageFibre A B).card := by
  let S := sphere (univ : Finset X) B k i
  have low : i≤k := by rw [←src,←sp];exact card_le_card inter_subset_left
  have sc : S.card=k.choose i*((Fintype.card X-k).choose (k-i)) := by
    simp only [S,sphere_card (subset_univ B) low,sb,card_univ]
  have valid (g : Perm X) (hg : g∈imageFibre A B) : P.map g.toEmbedding∈S := by
    have im : A.map g.toEmbedding=B := (mem_filter.mp hg).2
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa using sp⟩,?_⟩
    rw [←im,←map_inter,card_map,src]
  calc
    _ = ∑ _C∈S,(pairFibre A B P Q).card := by simp [sc]
    _ = ∑ C∈S,(pairFibre A B P C).card := by
      apply sum_congr rfl
      intro C hC
      obtain ⟨mem,rank⟩ := mem_filter.mp hC
      exact pair_fibre_uniform _ _ _ _ _ (sq.trans (mem_powersetCard.mp mem).2.symm) (dst.trans rank.symm)
    _ = ∑ g∈imageFibre A B,∑ C∈S, if P.map g.toEmbedding=C then 1 else 0 := by
      simp only [pairFibre,card_filter]
      rw [sum_comm]
    _ = _ := by
      have inside : ∀ g∈imageFibre A B, (∑ C∈S, if P.map g.toEmbedding=C then 1 else 0)=1 :=
        fun g hg => by simp [valid g hg]
      rw [sum_congr rfl inside];simp

#print axioms pairFibre
#print axioms pair_fibre_uniform
#print axioms conditional_sphere_mass
end
end Erdos722.PoissonOverlap
