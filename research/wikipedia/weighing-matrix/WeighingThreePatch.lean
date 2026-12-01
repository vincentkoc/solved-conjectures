import WeighingThreePacking

/-! Replacing the residual rows and columns while preserving the original packed blocks. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

variable {n : ℕ} (W : Square n)

theorem clean_covered {i : Fin n} (hi : i∈rowCover W) : Clean W i := by
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  exact ((mem_blocks W).mp hp).clean _ hi

theorem row_covered {i j : Fin n} (hi : i∈rowCover W) (hj : j∈support W i) : j∈colCover W := by
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨p,hp,((mem_blocks W).mp hp).inside _ hi hj⟩

theorem col_covered {i j : Fin n} (hj : j∈colCover W) (hi : i∈support W.transpose j) : i∈rowCover W := by
  obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨p,hp,((mem_blocks W).mp hp).outside _ hj hi⟩

abbrev RowsLeft := ↥(rowCover W)ᶜ
abbrev ColsLeft := ↥(colCover W)ᶜ

noncomputable def patch (F : Matrix (RowsLeft W) (ColsLeft W) ℤ) : Square n :=
  Matrix.of fun i j => if hi : i∈rowCover W then W i j else if hj : j∈colCover W then 0 else
    F ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩

theorem patch_keeps (F : Matrix (RowsLeft W) (ColsLeft W) ℤ) {i : Fin n} (hi : i∈rowCover W) (j) :
    patch W F i j=W i j := by simp [patch,hi]

theorem patch_ternary (ht : Ternary W) {F : Matrix (RowsLeft W) (ColsLeft W) ℤ}
    (hf : ∀ i j,F i j= -1 ∨ F i j=0 ∨ F i j=1) : Ternary (patch W F) := by
  intro i j
  by_cases h : i∈rowCover W
  · simpa [patch,h] using ht i j
  · by_cases g : j∈colCover W
    · simp [patch,h,g]
    · simpa [patch,h,g] using hf ⟨i,mem_compl.mpr h⟩ ⟨j,mem_compl.mpr g⟩

theorem patch_cross (F : Matrix (RowsLeft W) (ColsLeft W) ℤ) {i j : Fin n}
    (hi : i∈rowCover W) (hj : j∉rowCover W) (c : Fin n) :
    patch W F i c*patch W F j c=0 := by
  rw [patch_keeps W F hi]
  by_cases hc : c∈colCover W
  · simp [patch,hj,hc]
  · have hz : W i c=0 := by
      by_contra h
      exact hc (row_covered W hi (mem_support.mpr h))
    rw [hz,zero_mul]

theorem patch_residual (F : Matrix (RowsLeft W) (ColsLeft W) ℤ) (i j : RowsLeft W) :
    (∑ k,patch W F i.val k*patch W F j.val k)=∑ k,F i k*F j k := by
  have hi := mem_compl.mp i.property
  have hj := mem_compl.mp j.property
  let g (k : Fin n) := patch W F i.val k*patch W F j.val k
  change (∑ k,g k)=_
  calc
    _ = ∑ k∈(colCover W)ᶜ,g k := (sum_subset (subset_univ _) (fun k _ hk => by
      have hm : k∈colCover W := by simpa using hk
      simp [g,patch,hi,hj,hm])).symm
    _ = ∑ k : ColsLeft W,g k.val := (sum_coe_sort _ g).symm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      simp [g,patch,hi,hj,mem_compl.mp k.property]

theorem patch_original (ht : Ternary W) {F : Matrix (RowsLeft W) (ColsLeft W) ℤ}
    (hf : ∀ i j,F i j= -1 ∨ F i j=0 ∨ F i j=1)
    (hd : ∀ i j,∑ k,F i k*F j k=if i=j then 3 else 0) :
    IsWeighingMatrix 3 (patch W F) := by
  refine ⟨patch_ternary W ht hf,?_⟩
  ext i j
  suffices hc : (∑ k,patch W F i k*patch W F j k)=if i=j then 3 else 0 by
    simpa [Matrix.mul_apply,Matrix.one_apply] using hc
  by_cases hi : i∈rowCover W <;> by_cases hj : j∈rowCover W
  · simpa only [patch_keeps W F hi,patch_keeps W F hj] using dot_of_clean (clean_covered W hi) j
  · have hne : i≠j := by rintro rfl; contradiction
    simp [patch_cross W F hi hj,hne]
  · have hne : i≠j := by rintro rfl; contradiction
    simp [mul_comm (patch W F i _),patch_cross W F hj hi,hne]
  · let x : RowsLeft W := ⟨i,mem_compl.mpr hi⟩
    let y : RowsLeft W := ⟨j,mem_compl.mpr hj⟩
    change (∑ k,patch W F x.val k*patch W F y.val k)=_
    rw [patch_residual W F x y,hd]
    have hxy : x=y ↔ i=j := Subtype.ext_iff
    by_cases h : x=y
    · rw [if_pos h,if_pos (hxy.mp h)]
    · rw [if_neg h,if_neg (mt hxy.mpr h)]

#print axioms WeighingMatrix.ThreeStability.patch_original

end WeighingMatrix.ThreeStability
