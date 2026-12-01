import Mathlib

/-! # The matching induced by an interior blocker on extreme vertices -/

namespace Green70ExtremeBlockerMatching

open Set

theorem endpoint_unique {C : Set (ℝ × ℝ)} {x b y z : ℝ × ℝ}
    (hx : x ∈ C) (hy : y ∈ C.extremePoints ℝ) (hz : z ∈ C.extremePoints ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hby : b ∈ openSegment ℝ x y) (hbz : b ∈ openSegment ℝ x z) : y = z := by
  have hxb : x ≠ b := by
    rintro rfl
    exact hxy (left_mem_openSegment_iff.1 hby)
  have h₁ := (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ x y hby)).right_mem_image_Ici_of_left_ne hxb
  have h₂ := (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ x z hbz)).right_mem_image_Ici_of_left_ne hxb
  obtain ⟨u,hu,hur⟩ := h₁
  obtain ⟨v,hv,hvr⟩ := h₂
  have hc : Wbtw ℝ x y z ∨ Wbtw ℝ x z y := by
    rw [← hur, ← hvr]
    exact wbtw_or_wbtw_smul_vadd_of_nonneg x (b -ᵥ x) (zero_le_one.trans hu) (zero_le_one.trans hv)
  rcases hc with h | h
  · exact ((mem_extremePoints_iff_forall_segment.1 hy).2 x hx z hz.1 h.mem_segment).resolve_left hxy |>.symm
  · exact ((mem_extremePoints_iff_forall_segment.1 hz).2 x hx y hy.1 h.mem_segment).resolve_left hxz

end Green70ExtremeBlockerMatching

#print axioms Green70ExtremeBlockerMatching.endpoint_unique
