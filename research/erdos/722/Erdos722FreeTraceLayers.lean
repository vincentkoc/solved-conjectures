import Erdos722FreePairResources

/-! Summing trace sizes at one rank counts exactly the blocks with the
complementary number of free vertices, including empty trace fibres. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

theorem trace_layer_card {v k t r : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign t k)
    (U : Finset (Fin v)) (rk : r≤k) :
    ∑ R∈U.powersetCard r,(traceFibre D U R).card = (freeSizeLayer D U (k-r)).card := by
  have apart : (U.powersetCard r : Set (Finset (Fin v))).PairwiseDisjoint (traceFibre D U) := by
    intro R hR T hT ne
    refine disjoint_left.mpr fun B hB hC => ne ?_
    exact (mem_filter.mp hB).2.symm.trans (mem_filter.mp hC).2
  rw [←card_biUnion apart]
  apply congrArg card
  ext B
  constructor
  · intro h
    obtain ⟨R,hR,hB⟩ := mem_biUnion.mp h
    obtain ⟨hd,eq⟩ := mem_filter.mp hB
    have c := card_sdiff_add_card_inter B U
    rw [eq,(mem_powersetCard.mp hR).2,des.1 _ hd] at c
    exact mem_filter.mpr ⟨hd,by omega⟩
  · intro h
    obtain ⟨hd,sz⟩ := mem_filter.mp h
    have c := card_sdiff_add_card_inter B U
    rw [sz,des.1 _ hd] at c
    exact mem_biUnion.mpr ⟨B∩U,mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩,mem_filter.mpr ⟨hd,rfl⟩⟩

theorem singleton_trace_square_load {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) :
    4*∑ R∈U.powersetCard 1,(traceFibre D U R).card^2 ≤ (v-U.card)*(freeSizeLayer D U 4).card := by
  rw [←trace_layer_card (r:=1) des U (by decide),mul_sum,mul_sum]
  apply sum_le_sum
  intro R hR
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hR
  obtain ⟨x,rfl⟩ := card_eq_one.mp sz
  have lim := singleton_trace_free_load des U (singleton_subset_iff.mp sub)
  calc
    _ = ((traceFibre D U {x}).card*4)*(traceFibre D U {x}).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ lim

#print axioms trace_layer_card
#print axioms singleton_trace_square_load
end
end Erdos722.CyclicPacking
