import Erdos722FreePairResources

/-! Count all free pairs once across the layers of an arbitrary marked
Steiner pair design. This lets the different match costs share one budget. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

theorem free_pair_partition {v k : ℕ} {D : Finset (Finset (Fin v))}
    (des : D.IsBlockDesign 2 k) (U : Finset (Fin v)) :
    ∑ B∈D,(B \ U).card.choose 2=(v-U.card).choose 2 := by
  let P (B : Finset (Fin v)) := (B \ U).powersetCard 2
  have disj : (D : Set (Finset (Fin v))).PairwiseDisjoint P := by
    intro B hb C hc ne
    apply disjoint_left.mpr
    intro T tb tc
    obtain ⟨sub,size⟩ := mem_powersetCard.mp tb
    exact ne ((des.2 T size).unique ⟨hb,sub.trans sdiff_subset⟩
      ⟨hc,(mem_powersetCard.mp tc).1.trans sdiff_subset⟩)
  have cover : D.biUnion P=(univ \ U).powersetCard 2 := by
    ext T
    constructor
    · intro h
      obtain ⟨B,_,ht⟩ := mem_biUnion.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
        ⟨mem_univ _,(mem_sdiff.mp (sub hx)).2⟩,size⟩
    · intro h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp h
      obtain ⟨B,⟨hb,inc⟩,_⟩ := des.2 T size
      exact mem_biUnion.mpr ⟨B,hb,mem_powersetCard.mpr
        ⟨fun x hx => mem_sdiff.mpr ⟨inc hx,(mem_sdiff.mp (sub hx)).2⟩,size⟩⟩
  have count := congrArg card cover
  rw [card_biUnion disj,card_powersetCard,card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin] at count
  simpa only [P,card_powersetCard] using count

theorem free_layers_joint_load {v k : ℕ} {D : Finset (Finset (Fin v))}
    (des : D.IsBlockDesign 2 k) (U : Finset (Fin v)) :
    3*(freeSizeLayer D U 3).card+6*(freeSizeLayer D U 4).card+10*(freeSizeLayer D U 5).card≤
      (v-U.card).choose 2 := by
  have layer (j : ℕ) :
      (freeSizeLayer D U j).card*j.choose 2=∑ B∈D,if (B \ U).card=j then j.choose 2 else 0 := by
    rw [←sum_filter]
    simp [freeSizeLayer]
  have three := layer 3
  have four := layer 4
  have five := layer 5
  have c3 : Nat.choose 3 2=3 := by decide
  have c4 : Nat.choose 4 2=6 := by decide
  have c5 : Nat.choose 5 2=10 := by decide
  rw [c3] at three
  rw [c4] at four
  rw [c5] at five
  rw [←free_pair_partition des U,Nat.mul_comm 3,Nat.mul_comm 6,Nat.mul_comm 10,three,four,five,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro B _
  by_cases h3 : (B \ U).card=3
  · simp [h3]
  by_cases h4 : (B \ U).card=4
  · simp [h4,c4]
  by_cases h5 : (B \ U).card=5
  · simp [h5,c5]
  simp [h3,h4,h5]

#print axioms free_pair_partition
#print axioms free_layers_joint_load
end
end Erdos722.CyclicPacking
