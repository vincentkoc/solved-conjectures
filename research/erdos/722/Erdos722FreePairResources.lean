import Erdos722FiveFaceFlagCounts

/-! Free pairs are a resource shared across all traces on the fixed set.
The ambient order and the number of fixed vertices do not enter the bound. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

def freeSizeLayer {v : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v)) (j : ℕ) :=
  D.filter fun B => (B \ U).card=j

theorem free_layer_pair_load {v k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 k)
    (U : Finset (Fin v)) (j : ℕ) :
    (freeSizeLayer D U j).card * j.choose 2 ≤ (v-U.card).choose 2 := by
  classical
  let F := freeSizeLayer D U j
  let P (B : Finset (Fin v)) := (B \ U).powersetCard 2
  have disj : (F : Set (Finset (Fin v))).PairwiseDisjoint P := by
    intro B hB C hC ne
    refine disjoint_left.mpr fun T hTB hTC => ne ?_
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hTB
    have other := (mem_powersetCard.mp hTC).1
    exact (design.2 T size).unique ⟨(mem_filter.mp hB).1,sub.trans sdiff_subset⟩
      ⟨(mem_filter.mp hC).1,other.trans sdiff_subset⟩
  have sub : F.biUnion P ⊆ (univ \ U).powersetCard 2 := by
    intro T hT
    obtain ⟨B,_,hB⟩ := mem_biUnion.mp hT
    obtain ⟨inside,size⟩ := mem_powersetCard.mp hB
    exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (inside hx)).2⟩,size⟩
  have bound := card_le_card sub
  rw [card_biUnion disj,card_powersetCard,card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin] at bound
  have sizes : ∀ B∈F,(P B).card=j.choose 2 := fun B hb => by
    change ((B \ U).powersetCard 2).card=j.choose 2
    rw [card_powersetCard,(mem_filter.mp hb).2]
  simpa only [sum_congr rfl sizes,sum_const,nsmul_eq_mul,Nat.cast_id] using bound

theorem singleton_trace_free_load {v : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) {x : Fin v} (hx : x∈U) :
    (traceFibre D U {x}).card*4 ≤ v-U.card := by
  classical
  let F := traceFibre D U {x}
  let P (B : Finset (Fin v)) := B \ U
  have disj : (F : Set (Finset (Fin v))).PairwiseDisjoint P := by
    intro B hB C hC ne
    refine disjoint_left.mpr fun y hy hz => ne ?_
    have xy : x≠y := fun e => (mem_sdiff.mp hy).2 (e ▸ hx)
    have unique := design.2 {x,y} (by simp [xy])
    exact unique.unique ⟨(mem_filter.mp hB).1,insert_subset (singleton_subset_iff.mp (fibre_contains hB).2)
      (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)⟩
      ⟨(mem_filter.mp hC).1,insert_subset (singleton_subset_iff.mp (fibre_contains hC).2)
        (singleton_subset_iff.mpr (mem_sdiff.mp hz).1)⟩
  have sub : F.biUnion P ⊆ univ \ U := by
    intro y hy
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hb).2⟩
  have bound := card_le_card sub
  rw [card_biUnion disj,card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin] at bound
  have sizes : ∀ B∈F,(P B).card=4 := by
    intro B hb
    have sz := card_sdiff_add_card_inter B U
    rw [(mem_filter.mp hb).2,card_singleton,design.1 B (mem_filter.mp hb).1] at sz
    change (B \ U).card=4
    omega
  simpa only [sum_congr rfl sizes,sum_const,nsmul_eq_mul,Nat.cast_id] using bound

#print axioms free_layer_pair_load
#print axioms singleton_trace_free_load
end
end Erdos722.CyclicPacking
