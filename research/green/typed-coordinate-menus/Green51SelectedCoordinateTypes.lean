import Green51OccupancyMenuCounts
import Green51CoordinateCoverFamilies

/-! # Representation counts in a coordinate subgroup -/

open scoped Pointwise

open Finset Function Green51OccupancyTypes Green51ExactTilingMenus Green51NearTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise
variable (X : Type*) [Fintype X] [DecidableEq X] [AddGroup X]
variable {L b : ℕ}

def coordinate_load (B : Finset (Fin L → X)) (i : Fin L) (x : X) := (B.filter fun u => u i=x).card

theorem coordinate_row (B : Finset (Fin L → X)) (i : Fin L) (y : Fin L → X) :
    representation B (coordinate_kernel X i) y=coordinate_load X B i (y i) := by
  have test (u : Fin L → X) : u∈preimages (coordinate_kernel X i) y ↔ u i=y i := by
    constructor
    · intro mem
      obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
      have z : a i=0 := (mem_filter.mp ha).2
      simp [z]
    · intro h
      refine mem_image.mpr ⟨-u+y,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simp [h]
      · simp [sub_eq_add_neg]
  apply congrArg Finset.card
  ext u
  simp only [mem_inter,mem_filter,test]

theorem layer_count (B : Finset (Fin L → X)) (i : Fin L) (j : ℕ) :
    counts B (coordinate_kernel X i) j=(Fintype.card X)^(L-1)*(univ.filter fun x => coordinate_load X B i x=j).card := by
  have size (x:X) : (univ.filter fun y : Fin L → X => y i=x).card=(Fintype.card X)^(L-1) := by
    simpa using Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset X) i (mem_univ x)
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin L → X)) (univ.filter fun x => coordinate_load X B i x=j) (fun y => y i)
  simp only [size,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  rw [Nat.mul_comm]
  rw [counts]
  convert eq.symm using 1
  apply congrArg Finset.card
  ext y
  simp [coordinate_row]

theorem draw_load (v : Fin b → Fin L → X) (inj : Injective v) (i : Fin L) (x : X) :
    coordinate_load X (sample_image v) i x=Green51OccupancyTypes.multiplicity (fun j => v j i) x := by
  unfold coordinate_load sample_image Green51OccupancyTypes.multiplicity
  rw [filter_image,card_image_of_injective _ inj]

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.coordinate_load
#print axioms Green51TypedCoordinateMenus.coordinate_row
#print axioms Green51TypedCoordinateMenus.layer_count
#print axioms Green51TypedCoordinateMenus.draw_load
