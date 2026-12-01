import WeighingThreeExactBlock

/-! Isolated weight-three blocks meeting in any row or column coincide. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {n : ℕ} {W : Square n} {R C R' C' : Finset (Fin n)}

theorem block_shared_column (ht : Ternary W) (h : IsolatedBlock W R C)
    {i j : Fin n} (hi : i∈R) (hj : j∈R) : (support W i ∩ support W j).Nonempty := by
  have hu := card_le_card (union_subset (h.inside _ hi) (h.inside _ hj))
  have hc := card_union_add_card_inter (support W i) (support W j)
  rw [clean_card ht (h.clean _ hi),clean_card ht (h.clean _ hj)] at hc
  rw [h.cols] at hu
  exact card_pos.mp (by omega)

theorem block_uses_columns (ht : Ternary W) (h : IsolatedBlock W R C) :
    R.biUnion (support W)=C := by
  apply eq_of_subset_of_card_le
  · exact biUnion_subset.mpr h.inside
  · obtain ⟨i,hi⟩ : R.Nonempty := card_pos.mp (by rw [h.rows]; decide)
    have hx : (R.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi,h.rows]; decide)
    obtain ⟨j,hj⟩ := hx
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hc := card_union_add_card_inter (support W i) (support W j)
    rw [intersection_two ht (h.clean _ hi) hne.symm (block_shared_column ht h hi hj),
      clean_card ht (h.clean _ hi),clean_card ht (h.clean _ hj)] at hc
    have hx := card_le_card (union_subset (subset_biUnion_of_mem (support W) hi)
      (subset_biUnion_of_mem (support W) hj))
    rw [h.cols]
    omega

theorem block_eq_of_row (ht : Ternary W) (h : IsolatedBlock W R C) (h' : IsolatedBlock W R' C')
    {r : Fin n} (hr : r∈R) (hr' : r∈R') : R=R' ∧ C=C' := by
  have he : R=R' := by
    apply eq_of_subset_of_card_le _ (by rw [h.rows,h'.rows])
    intro i hi
    obtain ⟨c,hc⟩ := block_shared_column ht h hr hi
    obtain ⟨hcr,hci⟩ := mem_inter.mp hc
    exact h'.outside _ (h'.inside _ hr' hcr) (row_col.mpr hci)
  exact ⟨he,by rw [← block_uses_columns ht h,← block_uses_columns ht h',he]⟩

theorem block_eq_of_col (ht : Ternary W) (h : IsolatedBlock W R C) (h' : IsolatedBlock W R' C')
    {c : Fin n} (hc : c∈C) (hc' : c∈C') : R=R' ∧ C=C' := by
  rw [← block_uses_columns ht h] at hc
  obtain ⟨r,hr,hrc⟩ := mem_biUnion.mp hc
  exact block_eq_of_row ht h h' hr (h'.outside _ hc' (row_col.mpr hrc))

#print axioms WeighingMatrix.ThreeStability.block_eq_of_row
#print axioms WeighingMatrix.ThreeStability.block_eq_of_col

end WeighingMatrix.ThreeStability
