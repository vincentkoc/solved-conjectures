import Erdos722PrescribedRegularGroupPacking

/-! The only obstruction for a prescribed pair design of block size at least five is a full block. -/
namespace Erdos722.RegularPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X G : Type*} [Fintype X] [Group G] [Fintype G]

theorem prescribed_group_iff {D : Finset (Finset X)} {k : ℕ} (des : D.IsBlockDesign 2 k)
    (five : 5≤k) (two : 2≤Fintype.card X) (order : Fintype.card X=Fintype.card G) :
    HasDisjointRightTranslates D G ↔ k<Fintype.card X := by
  refine ⟨?_,fun proper => pack_prescribed_group des five proper order⟩
  rintro ⟨e,_,apart⟩
  by_contra! tooLarge
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq (by simpa using two : 2≤(univ : Finset X).card)
  obtain ⟨A,⟨a,_⟩,_⟩ := des.2 T sz
  have whole : A=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,des.1 _ a];exact tooLarge)
  have inD : (univ : Finset X)∈D := whole ▸ a
  have member (g : G) : (univ : Finset G)∈regularCopy D e g :=
    mem_regularCopy.mpr ⟨univ,inD,by simp⟩
  have lt : ({1} : Finset G).card<(univ : Finset G).card := by rw [card_singleton,card_univ,←order];omega
  obtain ⟨g,_,ng⟩ := exists_mem_notMem_of_card_lt_card lt
  exact disjoint_left.mp (apart g 1 (by simpa using ng)) (member g) (member 1)

#print axioms prescribed_group_iff
end
end Erdos722.RegularPacking
