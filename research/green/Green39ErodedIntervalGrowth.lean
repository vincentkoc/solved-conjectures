import Green39ProgressionErosion

/-! # Counting ends after eroding a thickened set -/

open Finset
open scoped Pointwise

namespace Green39ProgressionErosion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem ends_erosion (T : Finset G) (d : G) {k : ℕ} (kp : 0<k) :
    (ends (erosion (T+interval d k) d k) d).card ≤ (ends (T+interval d k) d).card := by
  let U := T+interval d k
  let E := erosion U d k
  by_cases one : k=1
  · simp [one,erosion,removed]
  have bigger : 1<k := by omega
  have sub : ends E d ⊆ (ends U d).image (fun z => z-(k-1) • d) := by
    intro x hx
    obtain ⟨xe,after⟩ := mem_filter.mp hx
    obtain ⟨xu,kept⟩ := mem_sdiff.mp xe
    have xu' : x+d∈U := by
      by_contra gone
      have endx : x∈ends U d := mem_filter.mpr ⟨xu,gone⟩
      exact kept (mem_image.mpr ⟨(x,0),mem_product.mpr ⟨endx,mem_range.mpr (by omega)⟩,by simp⟩)
    have pruned : x+d∈removed U d k := by
      by_contra no
      exact after (mem_sdiff.mpr ⟨xu',no⟩)
    obtain ⟨⟨z,i⟩,pair,eq⟩ := mem_image.mp pruned
    obtain ⟨ze,ir⟩ := mem_product.mp pair
    have ik := mem_range.mp ir
    change z-i • d=x+d at eq
    have back : z-(i+1) • d=x := by rw [succ_nsmul,←sub_sub,eq,add_sub_cancel_right]
    have top : i+1=k-1 := by
      by_contra ne
      have lt : i+1<k-1 := by omega
      exact kept (mem_image.mpr ⟨(z,i+1),mem_product.mpr ⟨ze,mem_range.mpr lt⟩,back⟩)
    exact mem_image.mpr ⟨z,ze,top ▸ back⟩
  exact (card_le_card sub).trans card_image_le

theorem expansion (U : Finset G) (d : G) (j : ℕ) :
    (U+interval d (j+1)).card ≤ U.card+j*(ends U d).card := by
  induction j with
  | zero =>
    simp [interval]
  | succ j ih =>
    let S := U+interval d (j+1)
    let R := (ends U d).image (fun x => x+(j+1) • d)
    have covering : U+interval d (j+1+1) ⊆ S∪R := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have ir := mem_range.mp hi
      by_cases early : i<j+1
      · exact mem_union_left _ (mem_add.mpr ⟨x,hx,i • d,mem_image.mpr ⟨i,mem_range.mpr early,rfl⟩,rfl⟩)
      have top : i=j+1 := by omega
      subst i
      by_cases next : x+d∈U
      · exact mem_union_left _ (mem_add.mpr ⟨x+d,next,j • d,mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,by rw [succ_nsmul];abel⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,next⟩,rfl⟩)
    have r : R.card≤(ends U d).card := card_image_le
    have total := (card_le_card covering).trans (card_union_le S R)
    change S.card≤_ at ih
    rw [Nat.succ_mul]
    omega

#print axioms ends_erosion
#print axioms expansion

end Green39ProgressionErosion
