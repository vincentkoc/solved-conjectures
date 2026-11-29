import Erdos722RefinementPackingConverse
import Erdos722CarrierMatchingMoments
import Erdos722LocalOverlapMoments

/-! Restrict an ambient partial design to the k-subsets of one carrier. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def candidates (T : Finset (Finset V)) (j : M.master) :=
  ((univ : Finset (Fin m)).powersetCard k).filter fun B =>
    B.map (carrierEmbedding j.val (M.design.1 _ j.property))∈T

theorem candidates_uniform (T : Finset (Finset V)) (j : M.master) :
    ∀ B∈M.candidates T j,B.card=k :=
  fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2

theorem candidates_unique {T : Finset (Finset V)} (h : uniqueThrough t T) (j : M.master) :
    uniqueThrough t (M.candidates T j) := by
  let e := carrierEmbedding j.val (M.design.1 _ j.property)
  intro S A B hS hA hB sa sb
  apply map_injective e
  exact h (S:=S.map e) (by rw [card_map,hS]) (mem_filter.mp hA).2 (mem_filter.mp hB).2
    (map_subset_map.mpr sa) (map_subset_map.mpr sb)

theorem local_score (T : Finset (Finset V)) (j : M.master) (g : Perm (Fin m)) :
    (M.scored M.pattern T j g).card=overlapScore M.pattern (M.candidates T j) g := by
  unfold scored overlapScore loadAt
  congr 1
  ext B
  by_cases hb : B∈M.pattern
  · simp only [mem_filter,hb,true_and,blockHit,mem_univ,candidates,mem_powersetCard,
      subset_univ,card_map,M.inner.1 B hb,map_map]
  · simp only [mem_filter,hb,false_and]

theorem carrier_candidates (T : Finset (Finset V)) (j : M.master) :
    transport (carrierEmbedding j.val (M.design.1 _ j.property)) (M.candidates T j)=
      j.val.powersetCard k ∩ T := by
  let e := carrierEmbedding j.val (M.design.1 _ j.property)
  have ue : univ.map e=j.val := carrier_image j.val (M.design.1 _ j.property) (Equiv.refl _)
  ext A
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_transport.mp h
    refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_map,M.candidates_uniform T j B hB]⟩,
      (mem_filter.mp hB).2⟩
    exact (map_subset_map.mpr (subset_univ B) : B.map e⊆univ.map e).trans (le_of_eq ue)
  · intro h
    obtain ⟨hh,hT⟩ := mem_inter.mp h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hh
    let B := univ.filter fun x => e x∈A
    have img : B.map e=A := map_preimage e A (ue.symm ▸ sub)
    refine mem_transport.mpr ⟨B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,img⟩
    · rw [←card_map (f:=e),img,sz]
    · exact img.symm ▸ hT

theorem supported_count (T : Finset (Finset V)) :
    (M.pool∩T).card=∑ j : M.master,(M.candidates T j).card := by
  rw [pool,biUnion_inter,card_biUnion]
  · calc _ = ∑ j : M.master,(j.val.powersetCard k∩T).card := (sum_attach _ _).symm
         _ = _ := sum_congr rfl (fun j _ => by rw [←M.carrier_candidates,card_transport])
  · intro P hp Q hq ne
    exact (disjoint_options M.design M.order hp hq ne).mono inter_subset_left inter_subset_left

#print axioms candidates_uniform
#print axioms candidates_unique
#print axioms local_score
#print axioms carrier_candidates
#print axioms supported_count
end
end Erdos722.BlockRefinements.Model