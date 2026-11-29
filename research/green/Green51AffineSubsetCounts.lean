import Green51ZeroSumSubsetCounts

/-! # Even zero-sum subsets under affine changes of coordinates -/

open Finset Green50Downsets Green51PerfectColumns
open scoped Classical
namespace Green51SixteenPhysical
local notation "F" => ZMod 2
local notation "V" => Cube 11

private theorem image_count_le (A : Finset V) (g : V ≃ₗ[F] V) (t : V) (j : ℕ) (even : 2∣j) :
    (subsets A j).card≤(subsets (A.image (fun x => g x+t)) j).card := by
  classical
  let f (x : V) := g x+t
  have inj : Function.Injective f := fun _ _ h => g.injective (add_right_cancel h)
  apply card_le_card_of_injOn (fun T => T.image f) ?_ (image_injective inj).injOn
  intro T hT
  obtain ⟨sub,z⟩ := mem_filter.mp hT
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp sub
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨image_mono f sub,(card_image_of_injective _ inj).trans sz⟩,?_⟩
  change ∑ y∈T.image f,y=0
  rw [sum_image (fun _ _ _ _ h => inj h)]
  simp only [f,sum_add_distrib,sum_const,sz]
  have zg : (∑ x∈T,g x)=0 := by
    calc
      _ = g (syndrome T) := (map_sum g id T).symm
      _ = 0 := by rw [z,map_zero]
  rw [zg,zero_add]
  obtain ⟨k,hk⟩ := even
  rw [hk,mul_comm,mul_nsmul,two_nsmul,ZModModule.add_self]

theorem affine_subset_count (A : Finset V) (g : V ≃ₗ[F] V) (t : V) (j : ℕ) (even : 2∣j) :
    (subsets (A.image (fun x => g x+t)) j).card=(subsets A j).card := by
  apply le_antisymm _ (image_count_le A g t j even)
  have h := image_count_le (A.image (fun x => g x+t)) g.symm (g.symm t) j even
  have cancel (x : V) : g.symm (g x+t)+g.symm t=x := by
    rw [map_add,LinearEquiv.symm_apply_apply,add_assoc,ZModModule.add_self,add_zero]
  have back : (A.image (fun x => g x+t)).image (fun x => g.symm x+g.symm t)=A := by
    rw [image_image]
    rw [show (fun x => g.symm x+g.symm t) ∘ (fun x => g x+t)=id from funext cancel,image_id]
  rwa [back] at h

end Green51SixteenPhysical
#print axioms Green51SixteenPhysical.affine_subset_count
