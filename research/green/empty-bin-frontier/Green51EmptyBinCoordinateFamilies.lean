import Green51HistogramHoleInclusion
import Green51TypedCoordinateMenus

/-! # Recovering near-cover probability from actual fixed-size coordinate samples -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51TypedCoordinateMenus Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51EmptyBinFrontier
open scoped Classical Pointwise Topology

noncomputable def cyclic_menu (b L : ℕ) : Finset (Finset (Fin L → ZMod ((b-1)+1))) :=
  coordinate_menu (ZMod ((b-1)+1)) L

theorem coordinate_order {b L : ℕ} (bp : 0<b) (lp : 0<L)
    (A : Finset (Fin L → ZMod ((b-1)+1))) (am : A∈cyclic_menu b L) :
    Fintype.card (Fin L → ZMod ((b-1)+1))=b*A.card := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp am
  rw [kernel_size,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.sub_add_cancel bp,
    show L=L-1+1 from (Nat.sub_add_cancel lp).symm,pow_succ]
  simp [Nat.mul_comm]

theorem near_coordinates {d : ℕ} (w : Fin (d+1) → ℕ) (wp : 0<total_mass w)
    (mean : (∑ j,w j*j.val)=total_mass w) {δ : ℝ} (few : proportions w (total_mass w) 0≤δ) :
    Tendsto (fun n => near_fraction (cyclic_menu (n*total_mass w) (budget w n n)) (n*total_mass w) δ)
      atTop (𝓝 1) := by
  have lower := (Green51TypedCoordinateMenus.original.{0} w wp mean zero_lt_one).2.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    exact type_implies_near _ _ _ _ (coordinate_order (Nat.mul_pos np wp) (show 0<budget w n n by unfold budget;omega)) few
  · exact Eventually.of_forall (fun n => near_at_most_one _ _ _)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.cyclic_menu
#print axioms Green51EmptyBinFrontier.coordinate_order
#print axioms Green51EmptyBinFrontier.near_coordinates
