import Green51SelectedCoordinateTypes
import Green51WordHistogramMembership

/-! # Matching coordinate word types to physical sum representation counts -/

open scoped Pointwise

open Finset Function Green51OccupancyTypes Green51ExactTilingMenus Green51NearTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise
variable (X : Type*) [Fintype X] [DecidableEq X] [AddGroup X]
variable {L b d : ℕ}

theorem coordinate_type (sz : Fintype.card X=b) (m : Fin (d+1) → ℕ) (fit : d≤b^(L-1))
    (v : Fin b → Fin L → X) (inj : Injective v) (i : Fin L) :
    sample_image v∈typed_samples (coordinate_kernel X i) b (proportions m b) ↔
      (fun k => v k i)∈good_words (Fin b) X m := by
  let a := b^(L-1)
  let word := fun k => v k i
  have bp : 0<b := sz ▸ Fintype.card_pos
  have ap : 0<a := Nat.pow_pos bp
  have lp : 0<L := Nat.zero_lt_of_lt i.isLt
  have order : Fintype.card (Fin L → X)=a*b := by
    simp only [Fintype.card_fun,Fintype.card_fin,sz,a]
    rw [←pow_succ,show L-1+1=L by omega]
  have ks : (coordinate_kernel X i).card=a := by rw [kernel_size,sz]
  have cnt (j : ℕ) : counts (sample_image v) (coordinate_kernel X i) j=a*height_count word j := by
    simp only [layer_count,draw_load X v inj,sz,a,height_count,word]
  have eq (j : ℕ) : (counts (sample_image v) (coordinate_kernel X i) j:ℝ)=
      Fintype.card (Fin L → X)*proportions m b j ↔ height_count word j=extended_counts m j := by
    have ar : (a:ℝ)≠0 := by positivity
    have br : (b:ℝ)≠0 := by positivity
    rw [cnt,order,Nat.cast_mul,Nat.cast_mul,proportions]
    rw [show (a:ℝ)*b*((extended_counts m j:ℝ)/b)=a*extended_counts m j by field_simp,mul_right_inj' ar]
    exact Nat.cast_inj
  rw [histogram_iff]
  constructor
  · intro h j
    by_cases small : j≤a
    · exact (eq j).mp ((mem_typed.mp h).2 _ (by rw [ks,mem_range];omega))
    · have zero : height_count word j=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have bad := (mem_filter.mp hx).2
        have limit := row_le (sample_image v) (coordinate_kernel X i) (fun _ => x)
        rw [coordinate_row,draw_load X v inj,ks] at limit
        exact small (bad ▸ limit)
      rw [zero,extended_counts,dif_neg (by change ¬j<d+1;omega)]
  · intro h
    exact mem_typed.mpr ⟨(image_card v).mpr inj,fun j _ => (eq j).mpr (h j)⟩

theorem coordinate_menu_type (sz : Fintype.card X=b) (m : Fin (d+1) → ℕ) (fit : d≤b^(L-1))
    (v : Fin b → Fin L → X) (inj : Injective v) :
    sample_image v∈samples (coordinate_menu X L) b (proportions m b) ↔ ∃ i,(fun k => v k i)∈good_words (Fin b) X m := by
  rw [mem_samples]
  constructor
  · rintro ⟨A,hA,h⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact ⟨i,(coordinate_type X sz m fit v inj i).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨coordinate_kernel X i,mem_image_of_mem _ (mem_univ i),(coordinate_type X sz m fit v inj i).mpr h⟩

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.coordinate_type
#print axioms Green51TypedCoordinateMenus.coordinate_menu_type
