import Erdos722TestBlocksInCharts

/-! An erased direction removes exactly one block through a second
prescribed point. Every block through the first pole can be selected. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

theorem loss_through_point (a : GL (Fin 2) K) (d : K) (hd : d≠0)
    (s : OnePoint K) (hs : a • ∞≠s) :
    ∃! B : Finset (OnePoint K),B∈lossesAt E a d ∧ s∈B := by
  obtain ⟨x,hx⟩ : ∃ x : K,a • (↑x : OnePoint K)=s := by
    cases eq : a⁻¹ • s with
    | infty => exact False.elim (hs (by rw [←eq,smul_inv_smul]))
    | coe x => exact ⟨x,by rw [←eq,smul_inv_smul]⟩
  obtain ⟨B,⟨hb,xb⟩,unique⟩ := omitted_partition E d hd x
  refine ⟨move a B,⟨mem_image.mpr ⟨B,hb,rfl⟩,hx ▸ (move_mem a B _).mpr xb⟩,?_⟩
  rintro C ⟨hc,sc⟩
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hc
  exact congrArg (move a) (unique C ⟨hC,(move_mem a C _).mp (hx ▸ sc)⟩)

theorem pencil_block_omittable (B : Finset (OnePoint K)) (hb : B∈design E) (hi : ∞∈B) :
    ∃ d : K,d≠0 ∧ B∈omitted E d := by
  obtain ⟨x,y,xy,xb,yb⟩ := block_two_finite E B hb hi
  have hd : y-x≠0 := sub_ne_zero.mpr xy.symm
  obtain ⟨C,hC,mem⟩ := omitted_translate E _ hd x
  obtain ⟨hc,ci,_⟩ := mem_filter.mp hC
  have xc := (mem x).mpr (show x∈axis E x (y-x) from ⟨0,by simp⟩)
  have yc := (mem y).mpr (show y∈axis E x (y-x) from ⟨1,by simp⟩)
  exact ⟨_,hd,(pencil_unique E xy hb hc hi xb yb ci xc yc).symm ▸ hC⟩

theorem loss_prescribed (a : GL (Fin 2) K) (B : Finset (OnePoint K))
    (hB : B∈poleBlocks E (a • ∞)) : ∃ d : K,d≠0 ∧ B∈lossesAt E a d := by
  obtain ⟨hb,hp⟩ := mem_filter.mp hB
  have back := sends_projective E a⁻¹ _ B hb hp
  have hi : ∞∈move a⁻¹ B := by simpa only [inv_smul_smul] using (move_mem a⁻¹ B _).mpr hp
  obtain ⟨d,hd,h⟩ := pencil_block_omittable E (move a⁻¹ B) back hi
  exact ⟨d,hd,mem_image.mpr ⟨_,h,by simpa only [inv_inv] using move_cancel a⁻¹ B⟩⟩

#print axioms loss_through_point
#print axioms pencil_block_omittable
#print axioms loss_prescribed
end Erdos722.ErasedDirections
