import Green51MultiplicityWordCounts

/-! # Recognizing all multiplicity counts of a word -/

open scoped Pointwise

open Finset Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def height_count (v : I → X) (j : ℕ) := (univ.filter fun x => Green51OccupancyTypes.multiplicity v x=j).card

theorem present_height (v : I → X) (x : X) : 0<height_count v (Green51OccupancyTypes.multiplicity v x) :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem histogram_iff {d : ℕ} (m : Fin (d+1) → ℕ) (v : I → X) :
    v∈good_words I X m ↔ ∀ j,height_count v j=extended_counts m j := by
  rw [word_witness]
  constructor
  · rintro ⟨w,hw,hv⟩ j
    by_cases fit : j<d+1
    · let i : Fin (d+1) := ⟨j,fit⟩
      have eq : (univ.filter fun x => Green51OccupancyTypes.multiplicity v x=j)=univ.filter (fun x => w x=i) := by
        ext x;simp only [mem_filter,mem_univ,true_and,hv]
        exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
      rw [height_count,eq]
      exact (congrFun hw i).trans (by simp only [extended_counts,dif_pos fit,i])
    · have empty : (univ.filter fun x => Green51OccupancyTypes.multiplicity v x=j)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x mem
        have bad := (mem_filter.mp mem).2
        rw [hv x] at bad
        exact fit (bad ▸ (w x).isLt)
      simp only [height_count,empty,card_empty,extended_counts,dif_neg fit]
  · intro all
    have fit (x : X) : Green51OccupancyTypes.multiplicity v x<d+1 := by
      by_contra miss
      have h := all (Green51OccupancyTypes.multiplicity v x)
      rw [extended_counts,dif_neg miss] at h
      exact (present_height v x).ne' h
    let w := fun x => (⟨Green51OccupancyTypes.multiplicity v x,fit x⟩ : Fin (d+1))
    refine ⟨w,?_,fun _ => rfl⟩
    funext j
    have eq : (univ.filter fun x => w x=j)=univ.filter (fun x => Green51OccupancyTypes.multiplicity v x=j.val) := by
      ext x;simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun e => congrArg Fin.val e,fun e => Fin.ext e⟩
    rw [Green51OccupancyTypes.multiplicity,eq]
    exact (all j).trans (by simp only [extended_counts,dif_pos j.isLt])

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.height_count
#print axioms Green51TypedCoordinateMenus.present_height
#print axioms Green51TypedCoordinateMenus.histogram_iff
